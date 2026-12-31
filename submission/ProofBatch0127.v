From Candidate Require Import ProofBatch0085 ProofBatch0090 ProofBatch0096 ProofBatch0100 ProofBatch0094 ProofBatch0060 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0007 ProofBatch0054 ProofBatch0057 ProofBatch0055 ProofBatch0039 ProofBatch0025 ProofBatch0065 ProofBatch0002 ProofBatch0121 ProofBatch0120 ProofBatch0126 ProofBatch0013 ProofBatch0059 ProofBatch0047 ProofBatch0040 ProofBatch0093 ProofBatch0102 ProofBatch0073 ProofBatch0080 ProofBatch0071 ProofBatch0011 ProofBatch0003 ProofBatch0023 ProofBatch0114 ProofBatch0097 ProofBatch0086 ProofBatch0044 ProofBatch0052 ProofBatch0111 ProofBatch0098 ProofBatch0034 ProofBatch0001 ProofBatch0045 ProofBatch0024 ProofBatch0062 ProofBatch0125 ProofBatch0082 ProofBatch0092 ProofBatch0076 ProofBatch0089 ProofBatch0104 ProofBatch0077 ProofBatch0035 ProofBatch0004 ProofBatch0067 ProofBatch0012 ProofBatch0072 ProofBatch0046 ProofBatch0037 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0036 ProofBatch0053 ProofBatch0028 ProofBatch0051 ProofBatch0032 ProofBatch0018 ProofBatch0041 ProofBatch0009 ProofBatch0070 ProofBatch0010 ProofBatch0056 ProofBatch0063 ProofBatch0058 ProofBatch0068 ProofBatch0069 ProofBatch0020 ProofBatch0081 ProofBatch0095 ProofBatch0083 ProofBatch0124 ProofBatch0066 ProofBatch0123 ProofBatch0022 ProofBatch0026 ProofBatch0084 ProofBatch0019 ProofBatch0101 ProofBatch0074 ProofBatch0088 ProofBatch0099 ProofBatch0087 ProofBatch0049 ProofBatch0103 ProofBatch0119 ProofBatch0122 ProofBatch0108 ProofBatch0075 ProofBatch0064 ProofBatch0109 ProofBatch0078 ProofBatch0091 ProofBatch0110 ProofBatch0106.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
Module QcUs.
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
Import Qjn Qhb QbZn QbhK QbUY QbUZ QbFO Qr2 Qih QZ QT QU QaF Qao QaE QdI QQ Qa9 Qai Qaq QJ Qb0 Qab QcKm QeG QcKw QcKn QcKi QcUr QcKq QcKj QcKX QY QN SiteTracker QG Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiTF input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya5 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yt4 bs tx msg cache ->mapped h ->Ygg h tx ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yg6 h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ych h ws bs ->w2n kb+128<=w2n ws ->w2n(YD bs)+64<=w2n log ->Y6p h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->YAj h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd) ->lreach opcode h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->body=YfU/\ Ya(set_locals ls(dec_clock x))(strlit "addr")target/\ Ygg(set_locals ls(dec_clock x))tx/\ Yg6(set_locals ls(dec_clock x))bs target.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Gap Sep Init Lex Call En.
pose proof(Yi25 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd M Links Ev Fr Kb K88 KB Order All Cache B Gap L Sep)as Clear.
destruct(Yi2I input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt Gd D Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW ltac:(intros u p ol ort v z Visit Enter Read;exact(Clear u YpG read_args ol Visit ltac:(split;reflexivity)))Lex Call En)as(-> &Addr&Post&_).
split;[reflexivity|split;[exact Addr|split;[exact Post|]]].
destruct(YMU h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
destruct(Yi1m h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YpG read_args op ol ort M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Arg).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Hit.
assert(E:Yl(set_locals ls(dec_clock x))=Yl z)by(rewrite Resume;reflexivity).
apply(Yii z _ bs target E).
apply(Yi2H z bs pl rows n bo arr tx log builder msg fence first kb h target Gd).
exact(Yi2B input ctxt s0 k lower sys(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value D Sys(QY.reached_trans _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Arg(YiTE h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)M Links Ev Fr Kb K88 KB Order All Cache B Gap L Init u YpG read_args ol Visit Called) (Clear u YpG read_args ol Visit Called)Read Cut).
Qed.
End QcUs.
Module QcUt.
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
Import QbUA QbkO QbUM QbUI QU QaE QaxT QQ QaL QN Qar Qau QG3 Qae Qad QaxI QnA QcI.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiTG {F}(s t:state 64 F)tx floor log kb address lo items hp outer registry count target ret:mapped s ->YGO s tx floor log kb address lo items hp outer registry count ->88<=w2n log ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEw=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YAI s hp outer target) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n log ->YA b len x ->memory t x=memory s x.
Proof.
intros M(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)Low Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&Floor&Each&_) &_).
pose proof(YRL s hp outer(Yq outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)))as Top.
set(owns:=fun(d:word 64)n=>(d=log/\n=YP) \/ (88<=w2n d/\24<=n/\w2n d+n<=w2n log)).
assert(JSize:24<=YP)by(vm_compute;discriminate).
assert(Bounds:forall d n,owns d n ->88<=w2n d/\24<=n/\w2n d+n<=w2n hp).
{ intros d n[[-> ->]|(Min&Sz&End)];lia. }
assert(Log:owns log YP)by(left;auto).
assert(Group:forall r,YaR s hp r ->w2n log+YP<=w2n(Yq r) ->Ydc s hp owns[r]).
{ intros r Tr Bound;split;[|intros q u[<-|[]][<-|[]];congruence].
intros q[<-|[]];split;[exact(proj1 Tr)|].
intros d n c k[[-> ->]|(Min&Sz&End)]Seg.
- exact(YeIJ s hp r log YP Tr Bound _ _ c k(conj eq_refl eq_refl)Seg).
- exact(YeIJ s hp r d n Tr ltac:(lia)_ _ c k(conj eq_refl eq_refl)Seg). }
destruct Choice as[Miss|(r&I&W&Pair)].
- assert(Q:YAI s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgHM s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(YgrB s t hp log outer target kb ret owns[]M H Base Al Fit J Cap Ro Q Table Addr(Group outer Ro Floor)ltac:(intros q[])Bounds Log K Miss Run)as(stop&row&src&Pt&Aligned&Grow&Eq&_&New&_&_&Gt&Unique&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
- destruct(Each r I)as(Tr&Earlier&Above&_).
pose proof(YeIi s hp kb r Al Tr Earlier)as Q.
destruct(YgH2 s t hp log r kb ret owns[]M H Fit J Cap Tr Q Pair K(Group r Tr Above)ltac:(intros q[])Bounds Log Run)as(stop&row&Pt&Aligned&Grow&Eq&_&_&Gt&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
Qed.
End QcUt.
Module QcUu.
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
Import QaC QbUA QbkO QbhX QbUN QbUM QbUI QZ QU QPg QQD Qvk Qaa QaE QaxT QQ Qcv QcTb QcUt Qda Qaz5 QaL QaQ QN Qar Qau QG3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTH {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->mapped s ->YbK s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YGO s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEw=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YAI s hp outer target) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->88<=w2n bs ->w2n bs+80<=w2n log ->Qda.account_snapshot s t bs tx.
Proof.
intros RX Away M Rows State Addr K Table Query Run Min Before.
pose proof Rows as(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_).
pose proof State as(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice).
pose proof Lay as(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Group0&ND&_).
destruct(YiTG s t tx floor log kb address lo items hp outer registry count target ret M State ltac:(lia)Addr K Table Query Run)as(endhp&_&_&_&Slab).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiQm s t bs tx top old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(Slab bs 80);try lia.
unfold YA;rewrite Yo by(pose proof(w2n_lt log);lia);lia.
- intros peer InOld.
assert(InA:List.In peer((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;now left).
split;[exact(proj1(proj1 Group0 peer InA))|].
intros b0 size a Seg Cell.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgmF s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
+destruct(YeWu s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YAI s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgHM s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YUp outer active).
assert(Group:Ydc s hp owns(outer::(items++rest))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsL _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))]. }
destruct(YgrB s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peers).
refine(Peers peer b0 size a _ Seg Cell).
apply List.in_or_app;right;apply YsL;split;[exact InA|].
destruct(YeWt s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(txRow&InTx&CellTx&_).
rewrite(proj2 Slot)in CellTx;injection CellTx as Eq.
rewrite Eq;unfold active in ND;rewrite<-List.app_assoc in ND.
exact(YeWN old(fresh++warm)peer txRow ND InOld(List.in_or_app _ _ _(or_introl InTx))).
+destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YUp r items).
assert(Group:Ydc s hp owns(r::(rest++active))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YsL _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yq r<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeIi s hp kb r Al Tr Earlier)as Q.
destruct(YgH2 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&Peers).
exact(Peers peer b0 size a(List.in_or_app _ _ _(or_intror InA))Seg Cell).
Qed.
End QcUu.
Module QcUv.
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
Import QbkO QbUI QU Qvk QaE QQ QaQ QN Qar Qau QG3 Qae.
Import panProps.
Import QhU QcC Qhb Qoh QFh Qag QZ Qc8c QcUt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTI {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X ws item:YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->mapped s ->YbK s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YGO s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEw=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YAI s hp outer target) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->88<=w2n log ->w2n bs<=w2n log ->Yaz s ws item ->Ych s ws bs -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->Yaz t ws item/\Ych t ws bs.
Proof.
intros RX Away M Rows State Addr K Table Query Run Low Before Live Place Gap High.
destruct(YiTG s t tx floor log kb address lo items hp outer registry count target ret M State Low Addr K Table Query Run)as(stop&Pt&Al&Grow&Earlier).
pose proof(YhYM s t bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X RX Away M Rows State Addr K Table Query Run)as Keep.
destruct(Ylq s ws bs item Live Place)as(Min&End).
destruct Live as(h&H&_&_&Base&R).
pose proof State as(_&_&_& (_&_&_&_&Hp&_) &_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop;refine(conj Pt(conj Al(conj(proj2 Grow)(conj Base _)))).
refine(YiR s t hp stop ws item R(proj1 Grow)_ Dom Byte _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yrp,s) (proj1 M)eq_refl _ _ Run).
+intros b len x Part Cell.
destruct(YlB s hp ws item Base R b len Part)as(Lb&Size&_).
destruct(N.lt_ge_cases(w2n log)(w2n b+len))as[Large|Small].
*destruct Part as[(-> & ->)|Seg];[lia|].
refine(Keep b len x(High b len Seg Large)_ Cell).
destruct(Gap b len Seg);[right|left];assumption.
*exact(Earlier b len x Lb Size Small Cell).
- destruct Place as(l&u&Lo&P).
pose proof R as(_& (_&Slot) &_&Room&_).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Lo|].
apply(YrD s t ws bs l u tab P S);[now rewrite E|].
intros x Lx Ux.
apply(Earlier ws(w2n bs-w2n ws)x Min ltac:(lia)ltac:(lia));unfold YA;lia.
Qed.
End QcUv.
Module QcUw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaL QbkV QbkO QbkX QbkY QbUI QU Qvk Qxr QaE QQ QaQ Qau QG3.
Open Scope N_scope.
Theorem YiTJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X:YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->mapped s ->YGO s tx prior log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEw=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YAI s hp outer target) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YZ t bs tx msg fence first X/\exists next,YbK t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros RX Sep M State Before L After Older Buf Hp Addr K Table Query Run RM Rows.
destruct(YgrY s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&RT&Saved) &Old&New).
pose proof(YgrX s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YgrT s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M RX State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Ygm registry p ->exists q,List.In q next/\Yq q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QcUw.
Module QcUx.
Import QFh QcUu Qda.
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
Import QcC QgW QbaI Qhb QbkO Qyx Qb3 QbVI QFt QZ QU Qvk QaE QQ Qaj Qcv QcUv QcUw QcJw QaL QaQ Qar Qau QaxJ QG3 QaT Qae QbA Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
  Theorem YiTK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item(lo:N): (forall h,Yn s h ->lo<=w2n h) ->mapped s ->YbK s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeIM,s)=(Some(panSem.Return ret),t) ->YZ s bs tx msg fence first X -> (forall q,List.In q items ->Yau X q) ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yaz s ws item ->Ych s ws bs -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->Qda.account_snapshot s t bs tx/\Yaz t ws item/\Ych t ws bs/\ YZ t bs tx msg fence first X/\ exists next,YbK t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros Lower M R0 B A Addr Key Table Pos Run RX Away Ord Buf RM Live0 Place Gap High.
pose proof(YC7 s bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)R0)as R.
destruct(Yhyp s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
pose proof(Ya3 s en bs tx msg fence first Entry X RX)as RE.
assert(RF:Yam fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya3 t fin bs tx msg fence first(eq_sym Exit)_ RM). }
assert(HighLog:lo<=w2n hp).
{ pose proof Selected as(_&_&_& (_&_&_&_&H&_) &_).
apply Lower;unfold Yn;rewrite<-(f_equal(@globals 64 _)Entry:globals en=globals s);exact H. }
assert(Query:eval en YEw=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YAI en hp outer target).
{ intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgTf en bs tx msg fence first hp outer target(Ycf s en bs tx msg fence first target(Ya3 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya3 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yav outer=20).
{ destruct(Ybo _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya8 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
}
split.
{ destruct(Ylq s ws bs item Live0 Place)as(Low&Fit).
refine(Yd3 s fin t bs tx Exit _).
refine(Ycg s en fin bs tx(Yd3 s s en bs tx Entry(Yji s bs tx))_).
exact(YiTH en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RE Away Me Re Selected Ad K T Query Update ltac:(lia)B). }
destruct(YiTI en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X ws item RE Away Me Re Selected Ad K T Query Update ltac:(lia)ltac:(lia) (YpV s en ws item Live0(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)) (YoJ s en ws bs Entry Place)Gap High)as(Curr&Placed).
split;[exact(YpV fin t ws item Curr(f_equal(@Yx _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(YoJ fin t ws bs Exit Placed)|].
destruct(YiTJ en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X RE Away Me Selected B ltac:(lia)A Ord Buf HighLog Ad K T Query Update RF Re)as(Own&next&Rows&Sep).
split;[exact(Ya3 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Sep].
refine(YcW fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B A Exit _).
apply(YC7 fin bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next);[|exact Rows].
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End QcUx.
Module QcUy.
Import QcTk Qda Qcr Qae.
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
Import QcC QgW Qhb Qc8a QbUS Qyx QKa QYy Qb3 QbcQ QFt QbU1 Qat QT QU FirstDirectRows Qan Qvk QaF Qah QaE QQ QbO Qt5 Qod Qb9l Qac Qai QJ Qb0 Qeq Qaj QRX QcUx QnN QY QaL QaQ QN Qar Qau QG QaT Qad.
Import QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiTL input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(lo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya5 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,Yn s h ->lo<=w2n h) ->YbK s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) -> (forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->Qda.account_snapshot s t bs tx/\Yaz t ws item/\Ych t ws bs/\ YZ t bs tx msg fence first X/\ exists next,YbK t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros D start Sys FromSys Work U P Lower Rows RT Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply Links;rewrite<-Id;exact Slot. }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgGq s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Yhd s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>YbK x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items).
pose proof(YcW s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Entry Rows)as Rc.
destruct(Yp8 s account ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(Place&Prefix).
assert(Mode:account_key_phase true account tx target/\Yfm account bs target \/Yfr account tx 8 20 target/\Yfr account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(YlT account bs tx msg fence first target(Ycf s account bs tx msg fence first target(Ya3 s account bs tx msg fence first Entry)Created) (YdY s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)). }
destruct(YiQu input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys(QY.reached_trans _ _ _ _ _ _ FromSys At)U P Read ltac:(lia)Work Sponge target Mode Arg Prefix Place)as(Placed&New).
pose proof(proj2(YiRG input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge Ta target Mode Arg))as Sacc.
assert(Both:R after/\YlM account after bs tx msg fence first(fun _ _=>True) /\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Ycf s account bs tx msg fence first target(Ya3 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlT account bs tx msg fence first target Ca(YdY s account bs tx Entry Ix))as(Kp&Kb).
pose proof(YhYJ(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split.
{ exact(YgYN input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
split;[exact Pass|left].
apply(Ycf after en bs tx msg fence first target(Ya3 after en bs tx msg fence first Frame)).
exact(Ycf account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgHX input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Rc). }
split;[|right;exact Pos].
exact(YhYI(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Ta). }
destruct Both as(Ra&Pass&Pos).
destruct(Pass X(Ya3 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcW after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Frame Ra)as Re.
assert(EnFloor:forall h,Yn en h ->lo<=w2n h).
{ intros h Ptr.
destruct Ta as(hp&_&_&_&H&_&Lim&_).
assert(Bound:lo<=w2n hp).
{ apply Lower;unfold Yn;rewrite<-(f_equal(@globals 64 _)Entry:globals account=globals s);exact H. }
destruct(YhV(Yh guestFn_get_account_optional)account after lo v(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj Bound Lim)))Read)as(top&Pt&Enough&_).
unfold Yn in Ptr;rewrite(f_equal(@globals 64 _)Frame:globals en=globals after)in Ptr.
rewrite Ptr in Pt;now injection Pt as<-. }
destruct(YiTK en fin bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item lo EnFloor Me Re B L Ad K Ox Pos Tail(Ya3 after en _ _ _ _ _ Frame X RaX)Away Ord Buf(Ya3 t fin _ _ _ _ _(eq_sym Exit)_ RM) (YpV after en ws item(proj1 New) (f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)) (YoJ after en ws bs Frame Placed)Disjoint Track)as(Slookup&Live&Pl&Own&next&Result&Gap).
split.
{ refine(Yd3 s fin t bs tx Exit _).
refine(Ycg s account fin bs tx(Yd3 s s account bs tx Entry(Yji s bs tx))_).
exact(Ycg account en fin bs tx(Yd3 account after en bs tx Frame Sacc)Slookup). }
split;[exact(YpV fin t ws item Live(f_equal(@Yx _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(YoJ fin t ws bs Exit Pl)|].
split;[exact(Ya3 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Gap].
exact(YcW fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B L Exit Result).
Qed.
Theorem YiTM input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya5 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbK s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) -> (forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->Yaz t ws item/\Ych t ws bs/\ YZ t bs tx msg fence first X/\ exists next,YbK t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros D start Sys FromSys Work U P Rows RT.
intros Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
refine(proj2(YiTL input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(w2n tx)D Sys FromSys Work U P _ Rows RT Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track)).
intros h H.
destruct RT as(top&_&_&_&Pt&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,Pt;rewrite Pt in H;injection H as<-;lia.
Qed.
End QcUy.
Module Qx0.
Import Qda.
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
Import Qmq QcC QgW Qb3 QeY Qat QT QU Qan QaF QaE Qt5 Qod Qai QJ Qb0 Qeq QcUy QfL QaL QaQ QG Qad QZ QN QbOS QbFP Qy9 Qvk Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae.
Local Opaque guestAst.
  Lemma YiTN {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first(w2n tx)L ->Yj7 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists keep,YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo keep/\ forall q,List.In q keep ->List.In q L.
Proof.
intros(prior& (rn&A) &_) (other&Live&Floor).
destruct(YfyH s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L A))Live)as(small&Meet&Spec).
destruct Meet as(m&all&Key&Cap&Dir&Hist&RM&OH&_).
destruct A as(_&_&_&_&_&_&Ext&Cv).
destruct(YfYY small L)as(keep&I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj2(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
*intros q Hit;exact(Each q(Sub q Hit)).
*intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
*intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;exact(proj1(proj1(I q)Hit)).
Qed.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiTO input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws address(lo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya5 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall h,Yn s h ->lo<=w2n h) ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yj7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->Yj7 t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qda.account_snapshot s t bs tx.
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM Lower(RT&item&addr&inner&Cache&Gaps&Disjoint&High&Rows&Away)Prior.
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/Yop ws item b len).
assert(RX:YZ s bs tx msg fence first Full).
{ refine(Yet s bs tx msg fence first Full _(YiM s bs tx msg fence first _ _ RT(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(YiTN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)as(keep&Start&Sub).
destruct(YiTL input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address keep target kb ret Full sys ws item lo D Sys FromSys Work U P Lower Start RX(fun q Hit=>Away q(Sub q Hit))Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint(fun b len Seg _=>or_intror(or_intror Seg)))as(Snap&_&_&_&next& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,next;exact Result|exact Floor].
Qed.
End Qx0.
Module QcUz.
Import Qda Qx0 Qy9.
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
Import QYy QbhK Qb3 QbFO Qr2 QFh Qat QT QU Qvk QaF QaE Qa9 Qai QJ Qb0 QcTR QeG QcUV Qo5 QcUU QfL Qud QN Qar Qau QG Qay Qbx Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTP body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=YfU/\w2n(YD bs)+64<=w2n log/\Ygg c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjh c bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall address lo,Yj7 c bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->Yj7 t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qda.account_snapshot c t bs tx) /\ Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yqr c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
set(builder:=BuilderKeyBuffer buf).
enough(Read: (forall lo item address inner,Yo1 c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yt4 bs tx msg item ->YbK c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->Qda.account_snapshot c t bs tx/\Ycc c t bs tx msg fence first/\ YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\ exists post,Yo1 t ws post kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg post/\forall hp,Yn c hp ->YoX hp item post)).
{ split.
{ intros address lo Prior.
destruct Init as(_&item&active&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(active=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst active.
destruct(YiTN c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)as(keep&Start&Sub).
assert(Clear:forall r,List.In r keep ->Yau(YV item)r).
{ intros q I b len u size Seg;exact(Sep q(Sub q I)b len u size(or_intror(or_intror Seg))). }
destruct(Read lo item address keep Cache Gaps Start Loc Clear)as(Snap&_& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,keep;exact Result|exact Floor]. }
pose proof(fun i a l p g r j o=>proj2(Read(w2n tx)i a l p g r j o))as Only;clear Read;rename Only into Read.
split.
- exact(YiPu c t bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)L Init Read).
- destruct Init as(_&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(Clear:forall r,List.In r inner ->Yau(YV item)r).
{ intros q I b len u size Seg;exact(Sep q I b len u size(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(_&_&it&Pc&_&Grow).
exact(YiPz c t ws item it(proj1(proj2 Cache))(proj1(proj2 Pc))Grow). }
- intros lo item address inner(Place&Prefix)Loc Rows Log Sep.
pose proof(Ylq c ws bs item(proj1 Prefix)Place)as(_&Bound).
destruct Choice as[->|(-> &Gap&Links&Sk)].
+exact(YiSg(Yh guestFn_get_storage_original)input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner D(or_introl eq_refl)Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 ltac:(lia)Rows Log Sep Run Cut).
+exact(YiSh input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner D Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut).
Qed.
Theorem YiTQ body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=YfU/\w2n(YD bs)+64<=w2n log/\Ygg c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjh c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yqr c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
exact(proj2(YiTP body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)).
Qed.
End QcUz.
Module QcV0.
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
Import QhU QZY Qyx QbNG QFt Qat QT Qag QU QaF Qao QaE QaU QcK7 QQ Qbd QaA Qcp QJ Qab Qaj QfL QrL QgM QnA QN QJV Qap QcTR Qjn QcUk.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiTR(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in let I:=fun x=>Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yqr s x in eval s Yar=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->I y/\Ya6 y ev rec) ->evaluate(Yz,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=YaY s(n2w 85)).
pose proof(Yix Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yah r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yl z=Yl y/\I y/\Ya6 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YAF Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Motion) &Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y/\be x=be y/\ (forall name,List.In name Yi7 ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\ (forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YU6 u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom&Byte&Keys&Words).
assert(Data:memaddrs v=memaddrs u/\be v=be u/\ (forall name,List.In name Yi7 ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_&D&B&K&_)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D&B&K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(Yfuu bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(YcW y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|exact(YiC y z ev rec(f_equal(@Yx _)SF)Stack)])Call)as(Next& (Dm&Byte&Keys&Words) &_).
assert(PC:YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first y t _ _ Dm Byte Words Prefix).
+intros name A;apply Keys;apply in_or_app;now left.
+rewrite(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 M)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)).
}
split;[|exact(YiT6 s y t ws item(proj1 Prefix)(proj1 PC)Motion)].
split;[exact(Yjg y t bs tx msg fence first X RT Dm Byte Keys Words)|].
exists item,address,inner;refine(conj(conj _ PC)(conj Loc(conj High(conj Clear(conj Next Sep))))).
- apply(Yhn y t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
Qed.
End QcV0.
Module QcV1.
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
Import QT Qav QaN Qkz Qaq QjZ SiteTracker QbVJ.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Definition no_setter:=excludes_site(fun _=>false)(fun f=>negb(bool_decide(f=strlit "set_storage"))).
Lemma YiTS {F} p(s:state 64 F)q u args:lreach p s q u ->YN q(strlit "set_storage")args ->no_setter p=true ->False.
Proof.
intros Lex Here Absent.
assert(B:no_setter q=true).
{ clear Here;induction Lex as[|a b c d L IH Step];[exact Absent|].
destruct Step;unfold no_setter in*;cbn[excludes_site]in IH;try apply andb_true_iff in IH as[_ IH];try apply andb_true_iff in IH as[U V];try exact IH;try assumption;destruct(negb _);assumption. }
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];unfold no_setter in B;cbn[excludes_site]in B;repeat match type of B with context[match ?o with _=>_ end]=>destruct o end;discriminate B.
Qed.
Fixpoint setter_tail(p:prog 64):option(prog 64):=if YgIi p then Some p else match p with|Dec _ _ _ b=>setter_tail b|DecCall _ _ f _ b=>if bool_decide(f=strlit "set_storage")then None else setter_tail b|Seq a b=>if no_setter a then setter_tail b else None|_=>None end.
Lemma YiTT {F} p:forall(s x:state 64 F)q args,setter_tail p=Some YgIk ->lreach p s q x ->YN q(strlit "set_storage")args ->caller_path YgIi YgIk x p s/\ q=panLang.Call(Some(None,None))(strlit "set_storage")YgIj.
Proof.
assert(Base:forall a(s x:state 64 F)q args,a=YgIk ->lreach a s q x ->YN q(strlit "set_storage")args ->caller_path YgIi YgIk x a s/\ q=panLang.Call(Some(None,None))(strlit "set_storage")YgIj).
{ intros a s x q args ->Lex Here.
destruct(Yew _ _ _ _ _ Lex)as[[->_]|[L|(u&_&L)]];[contradiction| |].
- destruct(YeNl _ _ _ _ _ _ L)as[[-> ->]|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? &Bad&_)];[split;[constructor|];reflexivity|discriminate Bad].
- exfalso;exact(YiTS _ _ _ _ _ L Here eq_refl). }
induction p;intros st sx prog0 actual Check Lex Here;cbn[setter_tail]in Check;try discriminate Check.
all:try(destruct(YgIi _)eqn:Mark in Check; [apply(f_equal(fun o=>match o with Some v=>v|None=>YgIk end))in Check;cbn in Check;rename Check into E;exact(Base _ _ _ _ _ E Lex Here)|]).
all:try discriminate Check.
- destruct(YmB _ _ _ _ _ _ _ Lex)as[[->_]|(v&E&Sh&L)];[contradiction|].
destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_dec;eassumption||reflexivity|exact Eq].
- destruct(no_setter p1)eqn:No in Check;[|discriminate Check].
destruct(Yew _ _ _ _ _ Lex)as[[->_]|[L|(u&A&L)]];[contradiction|exfalso;exact(YiTS _ _ _ _ _ L Here No)|].
destruct(IHp2 _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_seq;eassumption|exact Eq].
- destruct(bool_decide _)eqn:No in Check;[discriminate Check|].
destruct(Yf9 _ _ _ _ _ _ _ _ Lex)as[[->_]|(b&ls&rt&v&u&E&Run&Sh&Rt&L)].
+destruct Here as[Eq _];rewrite Eq in No;discriminate No.
+destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_bind;eassumption||reflexivity|exact Eq].
Qed.
Lemma YiTU:setter_tail(Yh guestFn_op_sstore)=Some YgIk.
Proof. vm_compute;reflexivity. Qed.
End QcV1.
Module QcV2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX QcQ.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr QOX Qsq QaT QaP QaZX QbM QaZY Qa7 Qau QEx QdC Qag Qho Qiq Qaao Qaap Qaat QDu QSj Qaau QcQ Qg5.
Import SourceSemantics.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k Yrs)(functions guestAst)&&keeps_key k Yrs after_block_read)Yxu=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi.
End QcV2.
Module QcV3.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QJ Qc4 ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import QaY.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QaxO QaxP Qab QbVJ.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
End QcV3.
Module QcV4.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QJ Qc4 ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import QaY.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QaxO QaxP Qab QbVJ.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QcV3.
Local Opaque guestAst.
Definition YiTV:=Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))):prog 64.
End QcV4.
Module QcV5.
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
Import Qa7 Qau QT QN Qhi Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QEc.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import QDu QhD.
Import SourceSemantics.
Local Opaque guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QcV4 Qam QaH QaM QeQ QBk.
Lemma YiTW {F}(s t:state 64 F)frame ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord frame) ->evaluate(YiTV,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,a<>frame ->memory t a=memory s a.
Proof.
intros C Ev Run;destruct(YaSx _ _ _ _ _ _ s t ret C(proj2 YaSz)Run)as(rv&u&Pc&Finish).
pose proof(Yj6 _ _ _ _ Finish)as Frame.
lazymatch type of Pc with evaluate(_,?x)=_=>set(en:=x)in*end.
change(FLOOKUP(globals en)(strlit "ev")=Some(ValWord frame))in Ev.
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcY _ _ _ _ _ _ Pc)as(v&Write&Return).
destruct(Yug _ _ _ _ Write)as(value&V);destruct(YBi _ _ _ _ V)as(x&y&_&_& ->).
destruct(YbS _ _ _ _ _ _(YdJ en _ frame 0 Ev)V Write)as(_&_&Keep).
destruct(Ybl _ _ _ _ Write)as(_&G).
pose proof(Yj6 _ _ _ _ Return)as Exit.
assert(E:Yl t=Yl v)by exact(eq_trans Frame Exit).
split;[change(globals(Yl t)=globals en);rewrite E;exact G|].
intros a Ne;change(memory(Yl t)a=memory en a);rewrite E;apply Keep;rewrite(proj1 WORD_ADD_0);congruence.
Qed.
End QcV5.
Module QcV6.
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
Import QjN QT QaM Qam QaG QaU QBk QfH Qaf Qaq QJ QgS Qab QcV1 QhD Qbi QaL QN SiteTracker QcV5 QbVJ QcV4 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YiTX {F}(h x z y:state 64 F)site args body ls rt v r:code h=Yi ->evaluate(opcode,h)=(r,y) ->Yah r ->lreach opcode h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists ret u fin,r=Some(panSem.Return ret) /\Yl u=Yl z/\ code u=Yi/\evaluate(YiTV,u)=(Some(panSem.Return ret),fin) /\ Yl y=Yl fin.
Proof.
intros C Run Good Lex Here En Writer.
destruct(YiTT _ _ _ _ _ YiTU Lex Here)as(Path&Eq).
subst site;destruct Here as(_& <-).
pose proof(YJ _ _ C _ _(Yaa _ _ _ _ Lex))as Cx.
destruct(evaluate(YgIk,x))as[out fin]eqn:Tail.
destruct(Ykm _ _ _ _ _ Path _ _ Tail)as(last&Eval&Exit).
rewrite Run in Eval;injection Eval as<- <-.
unfold YgIk in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite fix_clock_evaluate in Tail.
destruct En as(vs&Args&Look&Tick).
match type of Tail with context[evaluate(?call,x)]=>rewrite(evaluate_eqn call)in Tail end.
cbn[evaluate_body]in Tail;rewrite Args,Look in Tail.
destruct(clock x=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Writer in Tail.
destruct(negb _)in Tail;[injection Tail as Bad _;subst r;contradiction|].
set(u:=set_locals(locals x)z).
change(evaluate(YiTV,u)=(r,fin))in Tail.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Writer)Cx)).
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- exists ret,u,fin;exact(conj eq_refl(conj eq_refl(conj Cu(conj Tail Exit)))).
- change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(YjZ(YiTV,u)Cu ltac:(vm_compute;reflexivity)_ _ Tail exn eq_refl).
Qed.
Lemma YiTY {F}(z u fin t:state 64 F)ret ev bs pl rows n bo arr tx log builder msg fence first:Yl u=Yl z ->code u=Yi ->evaluate(YiTV,u)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->YE fin ev ->scratchStart<=w2n ev ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yam z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros U C Run T Act Low Tables.
assert(G:globals fin=globals u).
{ destruct(YaSx _ _ _ _ _ _ u fin ret C(proj2 YaSz)Run)as(rv&endpc&Pc&Finish).
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcY _ _ _ _ _ _ Pc)as(v&Write&Return).
pose proof(eq_trans(Yj6 _ _ _ _ Finish)(Yj6 _ _ _ _ Return))as Eq.
change(globals(Yl fin)=globals u);rewrite Eq;exact(proj2(Ybl _ _ _ _ Write)). }
unfold YE in Act;rewrite G in Act.
destruct(YiTW u fin ev ret C Act Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ycr u z bs pl rows n bo arr tx log builder msg fence first(eq_sym U)_).
pose proof(Ycr t fin bs pl rows n bo arr tx log builder msg fence first(eq_sym T)Tables)as Post.
pose proof Post as(hp&old&fresh&warm&Ptr&A&Bound&_).
refine(YXc fin u bs pl rows n bo arr tx log builder msg fence first hp hp Post Ptr _ A(conj(N.le_refl _)Bound)_ _(eq_sym D)(eq_sym B)_).
- unfold Yn;rewrite<-G;exact Ptr.
- now rewrite G.
- now rewrite G.
- intros a H;symmetry;apply Words;change(w2n hp<=scratchStart)in Bound;intro E;subst a;lia.
Qed.
End QcV6.
Module QcV7.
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
Import Qmq QcC QgW Qb3 QeY Qat QT QU Qan QaF QaE Qt5 Qod Qai QJ Qb0 Qeq QcUy QfL QaL QaQ QN QG Qad QZ QcKX QcTR QcUk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiTZ input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya5 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yqr origin s ->Yqr origin t).
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM(RT&item&address&inner&Cache&Gaps&Disjoint&High&Rows&Away).
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/Yop ws item b len).
assert(RX:YZ s bs tx msg fence first Full).
{ refine(Yet s bs tx msg fence first Full _(YiM s bs tx msg fence first _ _ RT(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(YiTM input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address inner target kb ret Full sys ws item D Sys FromSys Work U P Rows RX Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint(fun b len Seg _=>or_intror(or_intror Seg)))as(Live&Placed&Own&next&Result&Gap).
split;[|intro origin;exact(YiT6 origin s t ws item(proj1 Prefix)Live)].
split;[exact(Yet t bs tx msg fence first X Full Own(fun b len Pkt=>or_introl Pkt))|].
exists item,address,next;refine(conj(conj Placed _)(conj Gaps(conj Disjoint(conj High(conj Result Gap))))).
destruct Prefix as(_&Sep&KeyGap&_).
refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first Live Sep KeyGap _).
refine(Yet t bs tx msg fence first _ _(YiM t bs tx msg fence first _ Full RM Own)_).
intros b len[Part|Part];[now left|right;now right].
Qed.
Lemma YiTa {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:Yi12 s bs pl rows n bo arr tx log builder msg fence first kb(fun addr _=>w2n tx+72<=w2n addr) ->forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p.
Proof.
intros(_&prior&addr&lo&inner&Floor&reg& (rn&_&_&Dir&_) &_)p At.
destruct Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
rewrite At in Slot;injection Slot as Eq;now rewrite Eq,Id.
Qed.
End QcV7.
Module QcV8.
Import Qda Qx0 Qae Qy9.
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
Import QjC QbZG QgW QbZn Qb3 Qba2 Qih Qat QZ QT Qan QaF Qao Qni QaE Qgy QQ Qt5 Qod Qai Qaq QJ Qb0 Qeq QcKj QcKX QfL Qud QcV7 QY QaL QN SiteTracker QG Qad.
Import QcTR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTb input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YAj x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yam z bs pl rows n bo arr tx log builder msg fence first ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall address lo,(forall hp,Yn x hp ->lo<=w2n hp) ->Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yj7 z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qda.account_snapshot x z bs tx) /\ Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yqr origin x ->Yqr origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time RM Bundle.
destruct(YSO h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
pose proof(YAh x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdY x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi15 x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) (Ya3 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Yci s bs tx msg fence first target)in Query.
assert(ModeKey:(Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qgy.Yec s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygl s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
{ intros address lo Lower Live.
destruct(YiTO input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws address lo D Sys(reached_trans _ _ _ _ _ _ Path Visit)Work U Pair(YiTa x bs pl rows n bo arr tx log builder msg fence first kb Input)Room Low B L Addr Key ModeKey Run Time RM Lower Init(YWL x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live))as(Next&Snap).
exact(conj Next(Ycg x s z bs tx(Yd3 x x s bs tx eq_refl(Yji x bs tx))Snap)). }
exact(YiTZ input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws D Sys(reached_trans _ _ _ _ _ _ Path Visit)Work U Pair(YiTa x bs pl rows n bo arr tx log builder msg fence first kb Input)Room Low B L Addr Key ModeKey Run Time RM Init).
Qed.
Theorem YiTc input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YAj x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yam z bs pl rows n bo arr tx log builder msg fence first ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yqr origin x ->Yqr origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle.
exact(proj2(YiTb input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle)).
Qed.
End QcV8.
Module QcV9.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcC QoF QT Qav Qcg QbH Qc4 Qfa Qfm Qaq QJ QcTR QaS QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YiTd(p:prog 64):bool:=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_storage" \/f=strlit "get_storage_original") |_=>false end.
Local Example store_floor_checks:forallb(YaG YiTd writer_family)(functions guestAst)=true/\ check_marks[]opcode=true/\Yg2 opcode=true/\ excludes_site YmN YmT opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YiTe {F}(s x:state 64 F)low site f args:code s=Yi ->YaK low(globals s) ->reached opcode s site x ->YN site f args ->(f=strlit "get_storage" \/f=strlit "get_storage_original") ->YaK low(globals x).
Proof.
intros Code Init At Here Name.
destruct store_floor_checks as(Table&Marks&Pure&NoInit).
assert(NoReset:forall p z a,reached opcode s p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Hit;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Hit;try contradiction;destruct Hit as[->_];discriminate Off. }
refine(YnV opcode s low Code NoReset YiTd Table Marks Pure Init site x At _).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];destruct Name as[->| ->];reflexivity.
Qed.
Lemma YiTf {F}(s x y:state 64 F)site f args ws mid:code s=Yi ->reached opcode s site x ->YN site f args -> (f=strlit "get_storage" \/f=strlit "get_storage_original") ->FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yaz x ws mid ->Yqr s x ->Yqr x y ->Yqr s y.
Proof.
intros Code At Call Name Same Mid First Second hp w item next H A B.
pose proof Mid as(h&Ptr&Rest).
pose proof A as(h0&P&Al&Cap&Data).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(YiTe s x(w2n hp)site f args Code(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))At Call Name)as(h1&PH&Low&_).
unfold Yn in Ptr;rewrite Ptr in PH;injection PH as<-.
assert(Eq:w=ws).
{ destruct Data as(_&K&_).
destruct Rest as(_&_&_&Kx&_).
rewrite Same,K in Kx;now injection Kx. }
subst w.
intros b len Min Size Bound Clear.
exact(Second h ws mid next Ptr Mid B b len Min Size(N.le_trans _ _ _ Bound Low) (First hp ws item mid H A Mid b len Min Size Bound Clear)).
Qed.
End QcV9.
Module QcVA.
Import Qda QaC Qcp QaU QcUl QcUn QcUq Qy9 Qae.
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
Import QaC Qhr Qlt QFe QLn Qfk Qyx QbhK QdU Qb3 QeY QbVI QFt QbFO Qr2 Qih Qat QZ QT Qja QCD Qfb Qd5 Qan Qnn QaF Qao QaG QbI Qah QyX QyM QaE QfJ Qtp QdI QQ QbO Qac Qji Qai Qaq QJ Qeq Qab Qaj QcKm QeG QcUs QTX QcKi QcKj QcKX Qgz QwJ QfL QcUm Qud QcUz QcV0 QcV6 QcRx QcUp QcV8 QcL0 QeK QY QaL QaQ QN SiteTracker QG Qay Qbx QoW QaT Qcu.
Import QcTR QcV9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiTg input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yaw s ->YcD bs tx msg fence first s ev ->lower<=clock t ->YxL lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,YZ s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcK s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycx s bs tx msg fence first frames ->w2n YG<=w2n bs ->Yam t bs pl rows n bo arr tx log builder msg fence first -> (forall h site x args,reached Yz s opcode h ->lreach opcode h site x ->YN site(strlit "set_storage")args ->forall hp,Yn x hp ->low<=w2n hp) ->Yj7 s bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low -> (Yj7 t bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low/\Qda.account_snapshot s t bs tx) /\ ((forall p r,List.In(p,r)frames ->forall b len,YcK t p b len ->YcK s p b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t frames/\Yqr s t).
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge RuntimeEnd LowAt LiveS.
set(P0:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low).
pose proof X as(St& (Act&_) &Place).
pose proof(Yhze input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YEb s bs pl rows n bo arr tx log buf msg fence first frames ws item kb Storage Owner Res ltac:(lia)Cache)as Init.
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
enough(Branch:forall h z r,reached Yz s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yl t=Yl z) -> ((Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames) /\Yqr s z) /\P0 z/\Qda.account_snapshot h z bs tx) /\ Ya6 z ev rec).
{ split.
- refine(YiT8 s t ev rec bs pl rows n bo arr tx log buf msg fence first addr0 low Fetch Ms Fr Gap(YcS s ev rec St)Before After _ Run).
intros h z r At E Body Flow Returned.
destruct(Branch h z r At E Body Flow Returned)as((_&Post&Snap) &Stack).
exact(conj(conj Post(Ycg s h z bs tx(Yd3 s s h bs tx E(Yji s bs tx))Snap))Stack).
- intro Back.
destruct(YiTR s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames)Fetch Ms Fr Gap(YcS s ev rec St)Before After Name(fun h z r At E Body Flow Returned=>let Q:=Branch h z r At E Body Flow Returned in conj(proj1(proj1 Q))(proj2 Q))Run)as(Post&Motion).
split;[|exact Motion].
refine(YiOc t bs pl rows n bo arr tx log buf msg fence first frames ws kb(Yoa s frames)Post _).
intros p r In b len Alloc;exists p,r;exact(conj In(Back p r In b len Alloc)). }
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(YkZ input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YwT s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Start:store_scratch s ev rec l z).
{ refine(YiLS s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YhE s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }
assert(Writers:forall site args x body ls rt v y,lreach opcode h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->Yam y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiTX h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiTY y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep(eq_trans(Returned ret Result)Z)_ _ RuntimeEnd).
- unfold YE;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcS s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:(Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames) /\Yqr h z) /\P0 z/\Qda.account_snapshot h z bs tx).
{ destruct Post as((Out&Motion) &LiveZ);exact(conj(conj Out(YiQ0 s h z z E eq_refl Motion))LiveZ). }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(YiTA h z ev bs pl rows n bo arr tx log buf msg fence first kb ws(Yoa s frames)lower r addr0 low Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Yaa _ _ _ _ Lex))_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here((Pre&Prior) &LiveX&SnapX)En RunY EndY.
set(BundleY:=Yjh y bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames)).
assert(Still:BundleY/\ (forall origin,Yqr origin x ->Yqr origin y) ->BundleY/\Yqr h y).
{ intros(R&T);exact(conj R(T h Prior)). }
assert(ReadStep:(f=strlit "get_storage" \/f=strlit "get_storage_original") -> ((forall ad lo,Yj7(set_locals ls(dec_clock x))bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->Yj7 y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\Qda.account_snapshot(set_locals ls(dec_clock x))y bs tx) /\ BundleY/\Yqr x y) ->(BundleY/\Yqr h y) /\P0 y/\Qda.account_snapshot h y bs tx).
{ intros NameF(Next&R&Transfer).
split.
2:{ destruct(Next addr0 low(YWL x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveX))as(Ry&Sy).
exact(conj Ry(Ycg h(set_locals ls(dec_clock x))y bs tx(Yd3 h x(set_locals ls(dec_clock x))bs tx eq_refl SnapX)Sy)). }
destruct Pre as(_&nowitem&_&_& (_&Prefix) &_).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wsx&_).
assert(Wsh:FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Name. }
exact(conj R(YiTf h x y site f args ws nowitem(proj1 Mh) (Yaa _ _ _ _ Lex)Here NameF(eq_trans Wsx(eq_sym Wsh)) (proj1 Prefix)Prior Transfer)). }
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcT s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[apply Still|].
+refine(YiTC h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item(Yoa s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY).
+destruct(YiTD h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item(Yoa s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY addr0 low LiveX)as(Ry&Sy).
exact(conj Ry(Ycg h x y bs tx SnapX Sy)).
- pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi1m h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yii s h bs addr E Read)Ch(YoJ s h ws bs E Placed)PW Lex Here En)as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_intror eq_refl));refine(YiTP(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(Yoa s frames)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YAh x c bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames)Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2P s bs pl rows n bo arr tx log builder msg fence first Gd/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part)))]. }
assert(L0:Ygg h tx).
{ apply(proj2(YgP s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6p h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcW s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YC7 s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part))). }
assert(Tracked:YAj h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdY s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya3 h h bs tx msg fence first eq_refl)|].
destruct(YfD bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:YmJ bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcS s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yme s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2R input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Join:((forall ad lo,(forall hp,Yn x hp ->lo<=w2n hp) ->Yj7 x bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->Yj7 y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\Qda.account_snapshot x y bs tx) /\ BundleY/\ (forall origin,Yqr origin x ->Yqr origin y)) ->(BundleY/\Yqr h y) /\P0 y/\Qda.account_snapshot h y bs tx).
{ intros(Next&Old);destruct(Next addr0 low(LowAt h site x args At Lex Here)LiveX)as(Ry&Sy).
exact(conj(Still Old)(conj Ry(Ycg h x y bs tx SnapX Sy))). }
apply Join;refine(YiTb input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first(Yoa s frames)addr kb ws ev cm site args body ls rt v D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After _ RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre).
refine(Yi1v h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(YiTF input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yii s h bs addr E Read)Ch(YoJ s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_introl eq_refl));refine(YiTP YfU input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(Yoa s frames)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yaa _ _ _ _ Lex))))))RunY Cut _).
exact(YAh x c bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames)Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|split;[|exact(Yji h bs tx)];exact(YWL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E LiveS)].
split.
2:{ intros hp0 ww prev0 post0 H0 AA0 BB0.
destruct(live_cache_unique h ww prev0 ww post0 AA0 BB0)as(_& ->).
intros b0 len0 Min0 Size0 Bound0 Clear0;exact Clear0. }
refine(YAh s h bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames)Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
Theorem YiTh input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yaw s ->YcD bs tx msg fence first s ev ->lower<=clock t ->YxL lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,YZ s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcK s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycx s bs tx msg fence first frames -> (forall p r,List.In(p,r)frames ->forall b len,YcK t p b len ->YcK s p b len) ->w2n YG<=w2n bs ->Yfk s t bs tx msg fence first ->YfX bs pl rows n bo arr tx log buf msg fence first t frames/\Yqr s t.
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Back Sponge Regions.
pose proof Storage as(_&_&_&addr0&low&prior&_&R&_).
destruct(Regions(YS bs pl rows n bo arr tx log builder fence first)(proj1 L))as(more&Rt&Sub).
refine(proj2(YiTg input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 0 D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge(Yet t bs tx msg fence first _ more Rt Sub)_(ex_intro _ prior(conj R _)))Back).
- intros;apply N.le_0_l.
- intros q H;apply N.le_0_l.
Qed.
End QcVA.
Module QcVB.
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
Import Qhr Qlt QdU Qb3 Qat Qd5 Qan Qnn QaF QbR QaG QbI Qah QaE QQ QbF Qai QJ Qab QjP QlL Qk0 QJx Qgz QcVA Qjp Qj1 QvL QeK QaQ QN QG QoW Qcu QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiTi input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->YaI x ev rec tail ->You bs tx msg fence first x ->Ypo head bs msg x ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ys2 x msg ->YsS x bs tx msg fence first ->Yaw s ->lower<=clock t ->YxL lower s ev rec ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Yfk s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK t p b len ->YcK s p b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yqr s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Memory Fetch Run Move Nest X Reserved0 Old Back.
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
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfD bs tx msg fence first x s ev Eq Target)as T.
refine(YiTh input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak D Site Fetch Run X Fr Gap(proj2 L)U P Links T Time Memory Buf Before GapKey After Old _ Reserved0 Back Sponge Move).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
Qed.
End QcVB.
Module QcVC.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qhr Qlt QdU QFt Qat Qgi Qd5 Qan QaF QbR QaG QbI Qah QaE QQ QbF Qwk Qac Qji Qai QJ Qab Qq2 QjP QcKi QcKF QlL QcRy QYA Qk0 QJx Qgz QcL1 QcKk Qjp Qj1 QvL QcL0 QcK3 QjQ QeK QaQ QN QG QoW Qcu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiTj input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->YaI x ev rec tail ->You bs tx msg fence first x ->Ypo head bs msg x ->Yme s ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ys2 x msg ->YsS x bs tx msg fence first ->Yaw s ->lower<=clock t ->YxL lower s ev rec ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Yfk s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->xinv ev rec tail l t/\Yd9 s t ev rec/\ (forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets IxLive ActWarm Buf Journal Stack Owner Links Time Memory Fetch Run Move Nest X Reserved0 Old.
pose proof ActWarm as(e&rr&aa&ak&_&_&_&L).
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
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail Targets Chain Missing)). }
set(builder:=BuilderKeyBuffer buf)in*.
assert(Clear:Yhzu s msg((ev,rec)::tail)).
{ intros ws it Live p r I base len Rel;exact(proj1(proj2(proj2 Old))Reserved0 ws it Live p r I base len(or_introl Rel)). }
assert(Source:Yi2P s bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))).
{ destruct Old as(Cache&Loc&High&Write).
assert(Access:Qq2.YiHC bs pl rows n bo arr tx log builder msg fence first s((ev,rec)::tail)85).
{ refine(YiMk s _ bs pl rows n bo arr tx log buf msg fence first 85 Cache Loc(fun _=>Clear) (fun _=>Reserved0)_).
intros _;destruct Write as(address&lo&prior&BelowPrior&State&Floor&Gap0).
exists address,lo,prior;refine(conj(N.le_trans(w2n log) (w2n tx)lo ltac:(lia)BelowPrior)(conj State(conj Floor _))).
intros hp0 q Hp Ready Reg b0 len c sz Watch Seg;apply(Gap0 hp0 q Hp Ready Reg b0 len c sz);[|exact Seg].
destruct Watch as[(Rsv&p&r&I&Rel)|Cache0];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]]. }
destruct Access as[(ws&it&W&Low&Place&Case)|(_&Case)];[|exact(proj1(Case eq_refl))].
destruct(Case eq_refl)as(floor&kb&address&lo&inner&Guard&Rows).
exact(Yi2V s bs pl rows n bo arr tx log builder msg fence first ws it floor kb address lo inner _ W Low Place ltac:(lia)Rows Guard). }
pose proof(proj1 X)as Entry.
pose proof(Yi21 input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(YfD bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)Sponge Before After(Yi2S input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive Links(YfD bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)Journal ltac:(rewrite Run;exact Time)Source))as Duties.
refine(YiLT input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak D Site Fetch Run X Fr Gap(proj2 L)U P Time Memory Nest Buf Reserved0 Move(Yi1r input ctxt s0 k lower s ev rec msg D Site U P ltac:(rewrite Run;exact Time) (path_mapped _ _ _ _ M Site) (Yi20 start lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))Duties))_).
intros p r I base len Rel watch Cell.
refine(Yhzx s lower ev rec msg watch(Yhzv input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)D Site ActWarm(proj1 Source)Reserved0 Clear p r I base len Rel watch Cell)_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard Reserved0 p r I base len Rel)as Away.
destruct Reserved0 as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(YhzC base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(YdZ s bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcW x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfD bs tx msg fence first x s ev Eq Target)as Ta.
destruct(Yi1x input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi2R input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive Links Ta U P ltac:(rewrite Run;exact Time) (path_mapped _ _ _ _ M Site)Journal Source h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcVC.
Module QcVD.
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
Import Qlt QcC Qoh Qfk QFh QZ QaE Qog Qgz QeG Qhb QaQ QN Qar Qau Qay Qa7 Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiTk {F}(s t:state 64 F)bs tx msg:=forall ws item,Yaz s ws item ->Ych s ws bs ->Yt4 bs tx msg item ->Yaz t ws item/\Ych t ws bs.
Definition YiTl {F}(s:state 64 F)bs tx log msg fence first a:= (exists owns b len,YZ s bs tx msg fence first owns/\ owns b len/\w2n(YD bs)+64<=w2n b/\ YU log YP b len/\YA b len a).
Definition YiTm {F}(s:state 64 F)bs tx log msg fence first a:= (exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n ws<=w2n a/\w2n a+8<=w2n bs) \/YiTl s bs tx log msg fence first a.
  Theorem watched_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:YfX bs pl rows n bo arr tx log buf msg fence first s frames ->Yfk s t bs tx msg fence first ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiTm s bs tx log msg fence first a ->memory t a=memory s a) ->YiTk s t bs tx msg.
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&_)Move G Dom Byte Keep w q C _ _.
destruct(live_cache_unique s ws item w q Cache C)as(-> & ->).
destruct(Move _ Tables)as(more&Rt&Sub).
destruct Rt as(stop&_&_&_&Pt&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
specialize(Loc _ _ Cache).
pose proof(Ylq s _ bs _ Cache Place)as(_&Span).
destruct Cache as(hp&H&A&Max&Low&R).
pose proof R as(Bind& (_&Slot) &_&Room&Ready).
split.
- assert(Frame:YbY t hp ws item).
{ refine(YiR s t hp hp ws item R(N.le_refl _)G Dom Byte _).
intros b len addr Seg Cell;apply Keep.
destruct Seg as[(-> & ->)|Seg].
- left;exists ws;split;[exact Bind|unfold YA in Cell;lia].
- destruct(proj1(Gaps b len Seg))as[Below|Above].
+pose proof(YtS _ _ _ Ready _ _ Seg).
left;exists ws;split;[exact Bind|unfold YA in Cell;lia].
+right;eexists;exists b,len;exact(conj Tables(conj(or_intror(or_intror Seg))(conj Above(conj(Loc b len Seg)Cell)))). }
exists stop;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct Frame as(B&WordAt&Size&Old&Base&Width&Wide&Min&Ak&An&Ao&End&Shape).
do 11(split;[assumption|]);split;[|exact Shape].
assert(Last:more(array_order(table_arrays_at item)) ((Yc9(table_arrays_at item)+1)*8)).
{ apply Sub;right;right;right;right;right;split;reflexivity. }
exact(proj2(proj2(Bounds _ _ Last))).
- destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(YrD s t ws bs l u tab P S);[now rewrite E|].
intros addr Lo Hi;apply Keep;left;exists ws;split;[exact Bind|lia].
Qed.
End QcVD.
Module QcVE.
Import Qfb.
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
Import QbNG QFt QbOE QZ Qja QJ8 QDr QI6 Qvk QaF Qao QyX QyM QaE QQ Qac Qcp QJ Qaj QvL QN QG Qcu QaT Qlt Qgz QeK Qat Qd5 QbF Qgi QcJu Qar QcVD QYA Qag QhU Qnn QcTR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiTn input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya6 s ev rec ->Yaw s ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ (forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=fun y:state 64 HostMemory.HostMemory=>forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory s a).
assert(Keep:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y _ Mem Old ws Bind a L U;rewrite Mem;[exact(Old ws Bind a L U)|].
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya6 t ev rec).
2:{ exact(conj(proj1 Result)(proj1(proj2 Result))). }
refine(Yfuv Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiC s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfxe start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r M Hit Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&_&Same&St).
split;[exact Ry|split;[|exact St]].
intros ws Bind a L U;rewrite Same;[now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s)|].
pose proof(proj2(Yhyn input ctxt s0 k s ws kb D Site Bind Key)).
pose proof(proj1 Order).
split;[right;lia|split;[left;lia|split;[lia|]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YiTo input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->w2n log+YP<=w2n tx ->Yaw s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Yfk s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK t p b len ->YcK s p b len) -> (forall a,YiTl s bs tx log msg fence first a ->memory t a=memory s a) ->YfX bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yqr s t.
Proof.
intros D start M Site After Links Fetch Run Move Nest X Reserved0 Old Back High.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec(proj1 X))as Low.
refine(YiQ1 s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(watched_cache s t bs pl rows n bo arr tx log buf msg fence first _ Old Move _ Dom Byte _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1(path_mapped _ _ _ _ M Site))eq_refl _ _ Run).
+intros a[(ws&Bind&L&U)|Above];[|exact(High a Above)].
destruct Old as(_&_&_&address&lo&prior&_&R&Fl&_).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(items&Prev&_).
exact(proj2(YiTn input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links Prev Fetch Run)ws Bind a L U).
- intros address lo items R.
exact(proj1(YiTn input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links R Fetch Run)).
- intros _ p r I b len Part;split;[exact Reserved0|exists p,r;exact(conj I(Back p r I b len Part))].
Qed.
End QcVE.
Module QrB.
Import QmG Qda QOR.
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
Import QhU QZY QBG Qyx QbNG Qat QT Qag QU QSw QfX Qhj Qcl QaF QbL Qao QaG QaE QaU QQ Qbd Qac QaA Qcp Qaq QJ QaW Qab QrL QgM QN Qau QJV QbFZ SiteTracker Qap.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Local Abbreviation Step:=(@Yya F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Same:=(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After).
Definition YiTp(x:state 64 F):=Step x/\account_snapshot s x bs tx.
Lemma YiTq(x y:state 64 F):Yl y=Yl x ->YiTp x ->YiTp y.
Proof.
intros E(Sx&Snap);exact(conj(Same x y E Sx)(Yd3 s x y bs tx E Snap)).
Qed.
Lemma YiTr(x y:state 64 F):memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->YiTp x ->account_snapshot s y bs tx.
Proof.
intros D B Keep(((prior& (rn&_&_&_&_&RM&_) &_) &_) &Snap).
refine(Ycg s x y bs tx Snap(Y3u x y bs pl rows n bo arr tx log builder msg fence first _ RM(fun _ _ W=>W)D B _)).
intros a _ End _ _;exact(Keep a End).
Qed.
Definition YiTs main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YN7 ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.
Theorem tracked_return main(start t:state 64 F)lower ev rec:mapped start ->Ya6 s ev rec ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Step s ->YiTs main start lower ->evaluate(Yz,s)=(None,t) ->YiTp t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,y) ->Yah r ->YiTp y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgPL h y ev YiTp r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Data Inv;split.
+exact(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z Data(proj1 Inv)).
+destruct Data as(_&D&B&W);exact(YiTr x z D B W Inv).
- intros site f args x p ls rt v z Name At Here(Px&Snap)Call0 Eval Time0.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px Call0 Eval Time0)as(Post&Next).
exact(conj Post(Ycg s x z bs tx Snap Next)).
- exact(YiTq s h Eq(conj Seed(Yji s bs tx))). }
set(op:=255)in Fetch.
assert(Kind:List.In op YfYp)by(right;now left).
set(Q:=fun y:state 64 F=>YiTp y/\YE y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=YaY s(n2w op)).
pose proof(Yix main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(YiTq x y SF W)|].
unfold YE,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvm op))h ->Yl h=Yl s ->evaluate(Yh(Yvm op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YE in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvm op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvm op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en z op _ _ ret(YVZ op Kind) (YVY op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en z op _ _ exn(YVZ op Kind) (YVY op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(YiTq z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(YiTq last t Fin).
pose proof(YiTq z entry eq_refl Qz)as Entry.
split;[|exact(YiTr entry last Dom Be(fun a End=>Words a ltac:(lia))Entry)].
destruct Entry as((Rows&Place&Cache) &_).
split.
+apply(Yfut bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last Ynl _ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ynl,entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros;apply Words;lia.
+split.
{ refine(Yhn entry last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia. }
refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
*intros key I;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros;apply Words;lia.
Qed.
End Layout.
End QrB.
Module QcVF.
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
Import Qlt QcC QblJ QYy QeY Qat Qd5 QDz Qvk Qnn QbR QsP QbF QcQ1 QcKa Qov QlL QJx Qgz QwJ QfL QnA Qar Qau Qae QcTR.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiTt(s t:S)ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb:let frames:=(ev,rec)::tail in let builder:=BuilderKeyBuffer buf in YaI s ev rec tail ->nested_frames root stack frames ->xinv ev rec tail l s ->Yn s hp ->Ys2 s msg ->YsS s bs tx msg fence first ->YuH s ->Yfk s t bs tx msg fence first ->Ygss s t bs tx msg fence first ev hp ->rj_inv s ev rec tail l bs tx msg fence first t ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames) -> (forall item address inner,Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner -> (forall q,List.In q inner ->Yau(fun b len=>Yoa s frames b len \/Yop ws item b len)q) -> (forall b len,Yoa s frames b len ->forall c k,YV item c k ->YU b len c k) ->Yo1 t ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner) ->YfX bs pl rows n bo arr tx log buf msg fence first t frames/\Yqr s t.
Proof.
intros frames builder C N X Ptr Floor Owner Order Move Headers Post(_&item&address&inner&Pl&Gaps&Loc&High&Rows&Sep)Step.
destruct(Step item address inner Pl Rows Sep High)as(Pt&Next).
split.
2:{ refine(YiPz s t ws item item(proj1(proj2 Pl)) (proj1(proj2 Pt))_).
intros base Top b len _ _ _ Clear;exact Clear. }
destruct(YiHG s t ev rec tail l root stack bs tx msg fence first hp C N X Ptr Floor Owner Order Move Headers Post)as(_& (owns&R&All) &_).
pose proof X as(_& (_&Tl&_) &_).
destruct Post as(Xt&_&Obs).
pose proof(proj1(proj1 Xt))as St.
pose proof(YiMq s t ev rec tail root stack C N St Obs)as Ct.
destruct Headers as(Del&Log).
assert(Back:forall b len,YcK t ev b len ->YcK s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
assert(Old:YOs s(fun b len=>Yoa s frames b len \/w2n hp<=w2n b)).
{ intros e r rest Ch p v I b len Item;left;exact(YiMp s ev rec tail C e r rest Ch p v I b len Item). }
assert(Carry:YOs t(fun b len=>Yoa s frames b len \/w2n hp<=w2n b)).
{ refine(Yi1K s t ev rec tail root stack _ C N Tl Old St Obs _).
intros b len P;destruct(Back b len P)as[A|Fresh];[left;exists ev,rec;split;[left;reflexivity|exact A]|now right]. }
refine(YiOc t bs pl rows n bo arr tx log buf msg fence first frames ws kb(Yoa t frames)_ _).
2:{ intros p r I b len P;exists p,r;auto. }
split.
{ refine(Yet t bs tx msg fence first _ owns R _).
intros b len(p&r&I&P);exact(All ev rec tail Ct p r I b len P). }
exists item,address,inner;refine(conj Pt(conj Gaps(conj Loc(conj _(conj Next _))))).
- intros b len(p&r&I&P)c k Seg.
destruct(Carry ev rec tail Ct p r I b len P)as[A|Fresh];[exact(High b len A c k Seg)|right].
pose proof(proj1(proj2 Pl))as(h&H&_&_&Min&Ready).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(proj2(proj2(YlB s hp ws item Min Ready c k(or_intror Seg))))Fresh).
- intros q I b len c k[ (p&r&Hit&P)|Watch]Seg;[|exact(Sep q I b len c k(or_intror Watch)Seg)].
destruct(Carry ev rec tail Ct p r Hit b len P)as[A|Fresh];[exact(Sep q I b len c k(or_introl A)Seg)|right].
destruct Rows as(_& (_&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext I h old fresh warm Lay))as Rq.
pose proof(proj1 Lay)as H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(YRL s hp q c k Rq Seg)Fresh).
Qed.
End QcVF.
Module QcVG.
Import QcTb Qda Qaa QZ.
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
Import QcC QblB QbSv Qyx QJN QFh Qat Qnn QaE Qm4 Qey QmG QeK QaL QnA QaQ QN Qar Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma YiTu {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:YgV x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->memaddrs t=memaddrs x ->be t=be x -> (forall a,YgCe bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a) ->account_snapshot x t bs tx.
Proof.
intros(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Gr&_)Dom Byte Keep.
refine(YiQm x t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply Keep;left;left.
unfold YA;rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Gr row InGroup))|].
intros b len a Part Cell;apply Keep;left;right;right;right;exists row,b,len;auto.
Qed.
  Theorem YiTv {F}(s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(X:word 64->N->Prop)cursor top:let builder:=BuilderKeyBuffer buf in let Step:=@Yya F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in w2n log+YP<=w2n tx -> (forall q,List.In q L ->Yau(YcK s ev)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) ->Step x ->Yn x cursor ->Yn t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) -> (forall base len,X base len ->YcK s ev base len/\w2n msg+176<=w2n base/\ exists owns,YZ x bs tx msg fence first owns/\owns base len) -> (forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a) ->Step t/\account_snapshot x t bs tx.
Proof.
intros builder Step After SepRows SepCache(Rows&Placed&Cache)Ptr Pt Al Span Dom Byte Keys Owned Frame.
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Base&Woff).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yn in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,YgCe bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(YtT x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YA in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YA in J;lia].
destruct(YfGI x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybj x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y3b x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y3b x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y3b x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split;[|exact(YiTu x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygsk x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold YgCe,YiD;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YRL x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
apply Frame;[unfold YA in Cell;lia|].
intros d size Hit.
pose proof(SepRows r I d size b len(proj1(Owned d size Hit))Seg)as Clear.
unfold YU in Clear;unfold YA in Cell;lia.
- split.
{ apply(Yhn x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a _ Low;apply Frame;[lia|];intros b k U;destruct(Owned b k U)as(_&Above&_);lia. }
split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yn in Hp,H0;rewrite Hp in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(YiR x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*apply Keys;cbn;tauto.
*intros base len a R W.
destruct(YlB x hp ws item Low C0 base len R)as(_&_&End).
unfold YA in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc&Above&_).
destruct R as[(-> & ->)|Seg].
-- lia.
-- pose proof(SepCache d size Alloc base len Seg)as Away;unfold YU in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YrP x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcVG.
Module QcVH.
Import Qda.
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
Import QbYB QbZ7 Qbkj QBG Qb3 Qex Qci QZ QT Qa2 QGI Qcl Qnn Qao QfI QaG QaE QAJ QQ Qjs Qac Qbn Qaq QJ QmG QcVG QeK QlS QN Qar Qau Qjc SiteTracker Qc2 QiN Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YiTw {F}(s h x t:state 64 F)pl rows n bo arr log buf address lo kb ws item L ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=@Yya F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall q,List.In q L ->Yau(YcK s ev)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) ->Ycc s x bs tx msg fence first ->Q x ->mapped h ->YE h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcC s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yj s ev 136=Word tab ->forall a,YyM s tab ev a ->memory x a=memory s a) ->YgD x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Q t/\account_snapshot x t bs tx.
Proof.
intros Q Before After SepRows SepCache Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ywi At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2p _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf0 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qex.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgT 136)=Some(ValWord d))in Arg.
rewrite(Ye1 x ev 136 tab Eu(Ycm x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YG3 s x y tx msg Step(YN3 x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct(YHv(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y0r y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(FromY:Q t/\account_snapshot y t bs tx).
2:{ exact(conj(proj1 FromY)(Ycg x y t bs tx(Yd3 x x y bs tx eq_refl(Yji x bs tx))(proj2 FromY))). }
refine(YiTv s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(YeP s ev)cursor top After SepRows SepCache(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y eq_refl Old)Py Pt Al(conj More Cap)D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+exact(YbP _ _(YbL(strlit "journal_n")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbP _ _(YbL(strlit "journal")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbP _ _(YbL(strlit "journal_cap")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbP _ _(YbL(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbP _ _(YbL(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbP _ _(YbL(strlit "ws")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya3 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygrp s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QcVH.
Module Q3Y.
Import QcTk Qda QOR QaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbf Qjr QbYT QbUS Qih Qat QT QU Qan QaF Qaa Qah QaE Qgy QQ QbO QbF Qac Qai Qaq QJ Qb0 QmG QRX QY QN SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YiTx input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\Qda.account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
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
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygl x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
destruct(YiRG input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_introl(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgHX input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiQu input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Ycg en x _ bs tx(Yd3 en en x bs tx eq_refl(Yji en bs tx))_).
refine(Ycg x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(Yd3 y last st bs tx eq_refl _)end.
refine(Y3u y _ bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem YiTy input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\Qda.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YU2 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YiTx input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w ws item items D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Run)as(Z&Snap).
exact(conj Z(Ycg x y z bs tx(Yd3 x x y bs tx eq_refl(Yji x bs tx))Snap)).
Qed.
End Q3Y.
Module QcVI.
Import Qda QS4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qjr QgW Qbi2 QGC QdU Qb3 Qih Qat QT QU Qan QaF Qah QaE Qgy QQ Qa9 Qt5 Qod Qac Qai Qaq QJ Qb0 Qab QmG QTr QnN QY QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YiTz input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcD bs tx msg fence first o ev ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\Qda.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YgnC input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rows&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true y tx key/\ Yfm y bs key \/Yfr y tx 8 20 key/\Yfr y bs 72 20 key).
{ destruct Key as[Sep|New].
- assert(Mode:Yec y bs tx key).
{ destruct Sep as[Low|Hi];[exact(YpH y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
left;exact(Ygl y bs tx key(proj2(proj2 I))Mode).
- right;exact(YlT y bs tx msg fence first key(Ycf x y _ _ _ _ _ _(Ya3 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
destruct(YiQw input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v ws item kb D M0 Sys Path U P(conj Cache Rows)Before After Sponge Work Mode A Run Bound)as(Next&Live).
split;[exact(conj Live Next)|].
refine(Ycg x y z bs tx(Yd3 x x y bs tx eq_refl(Yji x bs tx))_).
refine(YiR6 input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run Bound Sponge I key _ A).
destruct Key as[Sep|NewKey];[now left|right].
exact(Ycf x y _ _ _ _ _ _(Ya3 x y _ _ _ _ _ eq_refl)NewKey).
Qed.
End QcVI.
Module QcVJ.
Import Qda Q3x.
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
Import Qjr QbYT QbW7 QbW1 Qat QZ QT QU Qcq Qaa QaE QQ QbF Qac Qaq QJ QmG Qls QN Qau SiteTracker Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(items:list table_instance).
Local Abbreviation Step:=(@Yya F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YiU0(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z/\Qda.account_snapshot x z bs tx.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygr o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rs&Cs).
split.
2:{ exact(Ycg x y z bs tx(Yd3 x x y bs tx eq_refl(Yji x bs tx)) (YiS1 y z ev bs pl rows n bo arr tx log builder msg fence first a _ v Fr RM Mx Act S168 S152 Key Run)). }
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before After Rs).
- exact(YgK7 y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End QcVJ.
Module QFC.
Import QrB Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QdU Qat QT Qan QaF QaE QQ Qa9 Qac Qai Qaq QJ Qb0 Qab Q3Y QmG QcVI QcVJ QN Qau SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Section Cases.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb ws:word 64) (item:table_instance)(items:list table_instance).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Definition YiU1 lower f:Prop:=forall h site args x body ls rt v z,reached Yz s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.
Theorem YiU2 input ctxt s0 k root stack ev rec tail l a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->mapped s ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->YiU1 lower(strlit "move_ether") ->YiU1 lower(strlit "emit_transfer_log") ->YiU1 lower(strlit "htab_set") ->YiTs s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Yz s lower.
Proof.
intros D start Sys U P Floor Before After Cache M B Loc Order Move Emit Del.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YiU0 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YiTy input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old).
- exact(YiTz input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Move h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Del h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Cases.
End QFC.
Module QcVK.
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
Import Qjr QbZ4 QBG QbZ3 Qbl7 QbYL QbiB QbiD QdU Qb3 QJN QbiJ Qih Qat QZ QT Qag Qcl Qan Qnn QaF QfI QaG Qah QcLA QaE QQ Qa9 QbF Qac Qai QJ QcVH QFC QY QnA QN Qar Qdm Qau SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiU3 input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev -> (forall q,List.In q items ->Yau(YcK s ev)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiU1 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "htab_set").
Proof.
intros D boot main builder Log SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycc s x bs tx msg fence first).
{ refine(YgRr h x site args(fun u=>Ycc s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yjg u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygsf input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKY input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygnm input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfa s u y _ _ _ _ _ Pre(Ya3 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi2s input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y12 input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YiTw s h x z pl rows n bo arr log buf address lo kb ws item items ev rec tail bs tx msg fence first hp site args body ls rt v Before After SepRows SepCache Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QcVK.
Module QcVL.
Import QcVG Qda.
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
Import HostMemory.
Import QhU QcC QbY8 QbXE QblA QblB Qbl8 QbXG QbSv Qyx QJN Qbhe QFh Qat QZ QT Qag Qa2 Qnn Qao QfI QaG QaE Qey QQ Qac QJ QmG QnA QN Qar Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YiU4 input ctxt s0 k(s:state 64 HostMemory.HostMemory)x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH ev ->YE s ev ->YE x ev ->YcC s ev rec ->Yj s ev 88=panSem.Word l ->YgOx s x ev ->w2n log+YP<=w2n tx ->Ykp s bs tx msg fence first ev -> (forall q,List.In q L ->Yau((YcK s ev))q) -> (forall b len,(YcK s ev)b len ->forall c k,YV item c k ->YU b len c k) ->Y1S s x bs pl rows n bo arr tx log builder msg fence first ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot x t bs tx.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Res SepRows SepCache Pres(Rows&Placed&Cache)Run.
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgMP x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbP _ _(YbL(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbP _ _(YbL(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,YgCe bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Ygsj input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm D M Visit Fr E Ex Live Slot Head After Res(Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
destruct(Ylq x ws bs item Cx Placed)as(Base&Off).
assert(Older:forall a,w2n a+8<=w2n hp -> (forall data cap,Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->(YcK s ev)data(8*cap) ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->memory t a=memory x a).
{ intros a Low Away.
refine(Y06 input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim Low _ Run).
refine(Ygsg s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size Small Heap.
apply(Away data cap Data Size Small Heap);right;exists l,cap;auto 8. }
assert(Band:forall a,w2n a+8<=w2n bs ->memory t a=memory x a).
{ intros a Low;pose proof Lay as(_&_&_&_&_&_&MF&FH&_).
apply Older;[lia|];intros data cap Data Size Small Heap _.
destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia. }
split;[|exact(YiTu x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygsk x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;destruct I as[<-|[<-|[<-|[]]]].
*exact(YbP _ _(YbL(strlit "journal_n")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbP _ _(YbL(strlit "journal")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbP _ _(YbL(strlit "journal_cap")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold YgCe,YiD;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YRL x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
unfold YA in Cell;apply Older;[lia|].
intros data cap _ _ _ _ Chain.
pose proof(SepRows r I data(8*cap)b len Chain Seg)as Away;unfold YU in Away;lia.
- split;[apply(Yhn x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;auto|].
split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(YiR x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_emit_transfer_log,x)(proj1 Mx)eq_refl _ _ Run).
*intros base len a R W.
pose proof(YlB x hp ws item Low C0 base len R)as(_&_&End).
unfold YA in W;destruct R as[(-> & ->)|Seg];[apply Band;lia|].
apply Older;[lia|];intros data cap _ _ _ _ Chain.
pose proof(SepCache data(8*cap)Chain base len Seg)as Away;unfold YU in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YrP x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcVL.
Module QcVM.
Import Qda.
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
Import Qjr QBG QbZ3 Qbl7 QbYL QbiB QdU Qb3 QJN Qih Qat QZ QT Qag Qcl Qan Qnn QaF QfI QaG Qah QaE QQ Qa9 QbF Qac Qai QJ QmG QFC QcVL QY QN Qar Qdm Qau SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiU5 input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev -> (forall q,List.In q items ->Yau(YcK s ev)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiU1 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "emit_transfer_log").
Proof.
intros D boot main builder Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKY input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygsf input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Rel.
assert(FromY:(@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items)z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ycg x y z bs tx(Yd3 x x y bs tx eq_refl(Yji x bs tx))(proj2 FromY))). }
refine(YiU4 input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Res SepRows SepCache _(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Call).
intros _ owns Rt;exact(Ya3 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End QcVM.
Module QY9.
Import Qac QcU3 Qda QcTf Qoq QaT Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZ QT QbMP Qb0c Qav Qd8 QajC QaE QQ Qa9 QdX QfH QdH Qaf Qaq QacZ QJ QbMN Qaj QN Qdm Qay QbMU Qbx Qak QEJ.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu4:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu4,One)) /\ YeV(strlit "htab_set")=true/\YeV(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Lemma Y0s {F}(s t:state 64 F)bs tx:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->account_snapshot s t bs tx.
Proof.
intros Mem Dom Byte;split.
- intros spec I z h br R Name Keep;split.
+unfold Yj;rewrite Mem;exact Name.
+intros b len a Part Cell;rewrite Mem;exact(Keep b len a Part Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(Yl6 t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym Dom) (eq_sym Byte)_).
intros;now rewrite Mem.
+unfold Yj in Slot;now rewrite Mem in Slot.
Qed.
Theorem YiU6 {F}(en caller:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached clear_storage en YJq caller ->account_snapshot en caller bs tx.
Proof.
intros Map(Ready&Reads&Floor&Linked)Order Key High After At.
set(P:=fun s=>account_snapshot en s bs tx).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Snap.
exact(Ycg en s t bs tx Snap(Y0s s t bs tx(f_equal fst Data)Dom Byte)). }
assert(Seed:P en)by exact(Yji en bs tx).
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YJq=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdaT clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en YJq caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdA _(@Yb2 F 10)p Good s t r(YJ _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb2 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcN s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YVj en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yeg s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y2X en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(Ycg en z t bs tx(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YiR0 z t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 24 52 56 32)tab ret(proj1 Tz)ltac:(right;right;now left)Field(path_mapped _ _ _ _ Map Entered)T _).
left;exists key,(n2w 1);exact(conj K(conj V Run)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcN s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu4 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))).
{ rewrite(Ynz en z clear_storage Yu4(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(YjL z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(YVj en s p(strlit "sk_make")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
refine(Ycg en s t bs tx Live _).
exact(YiRv s t bs pl rows n bo arr tx log builder msg fence first(proj1 Order)ltac:(lia)Names Domain Byte Words(proj1 Init)).
Qed.
End QY9.
Module QcVN.
Import QY9 QcU2 Qb3O QaQ.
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
Import QaC Qat QZ QT QU Qvk Qaa QaE QQ Qac QJ QcTf Qda QbLm QN QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiU7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first rowfloor kbuf address lo L tab key ret:mapped s ->YbK s bs pl rows n bo arr tx rowfloor log kbuf address builder msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M(prior& (rn&N&_&D&_&R&_) &_)Before After Slot T K Run.
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YfqN(Yh guestFn_jdel)s s t hp log tab key rn ret M H Lim Fit J Cap T K N(reached_root _ _)Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y0s s t bs tx(f_equal fst Same)Dom Byte). }
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:YZ en bs tx msg fence first owns).
{ refine(YW8 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 32=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ycg s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yd3 en fin t bs tx Ft _).
refine(YiR0 en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 32 20 24 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
now right.
Qed.
End QcVN.
Module QcVO.
Import QY9 QcVN Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbNu Qjn Qbkw Qbkz Qbl0 QPE QdU Qat QZ QT QT4 QbMP Qvk QaE QQ Qa9 Qac QJ Qab Qaj QY QN Qdm QG Qay QbMU Qbx QaT QBK Ql9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
  Theorem YiU8 start u t ret L ws item kb:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YsA log L item ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->account_snapshot u t bs tx.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(Yzk a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfwK a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yfsb u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Y0s u t bs tx(f_equal fst Early)Domain Byte).
- assert(Pre:P caller).
{ refine(YgsT u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YgsS x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
pose proof(YiU6 u caller bs pl rows n bo arr tx log builder msg fence first Map Init Order Key KeyGap After At)as Scan.
refine(Yd3 u last t bs tx Exit _).
refine(Ycg u z last bs tx(Yd3 u caller z bs tx Entry Scan)_).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YVj u caller YJq(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yeg caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry) (conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YZf u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
exact(YiU7 z last bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L tab addr value(path_mapped _ _ _ _ M Path)Rz Before After Slot T K Eval).
Qed.
End Loss.
End QcVO.
Module QcVP.
Import QcU2 Qb3O QaQ.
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
Import QaC Qat QZ QT QU Qaa QaE QQ Qac QJ QcTf Qda QkQ QaL QN QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiU9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEt(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:YZ en bs tx msg fence first owns).
{ refine(YW8 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 16=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ycg s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yd3 en fin t bs tx Ft _).
refine(YiR0 en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 16 20 24 32)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.
End QcVP.
Module QcVQ.
Import QHZ QY9 QcVP Qda.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZY Qjn QbZL QgW QEF QbfH QdU QFt QFw QZ QT QHn QbMQ QU Qvk QaE QQ Qa9 Qac QE4 QJ Qeq Qab Qaj QeP QbMW QbMV QaL QN8 QN Qau QG Qay Qbx QaT Qae QdS QkR Qa0 QEJ QBK Qni Ql9 Qbkv.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUA(start en t:S)floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YsA log L item ->Rows en ->Cache en -> (forall u v value,reached commit en clear_storage u ->R u ->Yb1 u bs tx ->Yb6 u tx -> (forall spec,List.In spec tx_rows ->Ygq u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->account_snapshot u v bs tx/\Rows v/\Cache v) ->mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")ca ->(YcL bs ca \/Yh9 en bs tx msg fence first ca) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->account_snapshot en t bs tx/\Rows t/\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>account_snapshot en st bs tx/\R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ (YcL bs ca \/Yh9 st bs tx msg fence first ca) /\Rows st/\Cache st).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu);split.
{ exact(Ycg en u v bs tx Snap(Y0s u v bs tx(f_equal fst Data)Dom Byte)). }
split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(YoM u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(Yuh u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ygs8 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzb en u tx Code Visit Ts)as(tab&k&val&_&Slot&T&Arg&V).
exact(Ycg en u v bs tx Snap(YiU9 u v bs pl rows n bo arr tx log builder msg fence first tab k val value(path_mapped _ _ _ _ Map Visit)Tables Before After J C Slot T Arg V Eval)). }
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yyw en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YfsT en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+destruct(YgsK en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(YoM u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)as(Step&Layout).
split;[exact(Ycg en u v bs tx Snap Step)|].
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(YoM u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgSL u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(Y18 en t ret P Code Same Writers Run(conj(Yji en bs tx)(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0))))))))as(Sn&_&_&_&_&_&Result).
exact(conj Sn Result).
Qed.
End QcVQ.
Module QcVR.
Import Qbl1 QcVO QcVQ Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjn Qbkw Qbl0 QdU Qat QT QT4 QbMP QU Qvk QaE QQ Qa9 Qac QJ Qab QY QN Qdm QG Qay QbMU Qbx QaT QBK Qni Ql9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Theorem YiUB start u t ret ca L ws item kb:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YsA log L item ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->(YcL bs ca \/Yh9 u bs tx msg fence first ca) ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->account_snapshot u t bs tx/\Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YiUA start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
split.
- exact(YiU8 bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
- exact(YgsU bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
Qed.
End Loss.
End QcVR.
Module QcVS.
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
Import QT Qag QaV Qa8 Qm0 QIJ QsM Qbg QdV QcR Qaf QJ QY Qj3 QN QG QiT.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem YiUC input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_move_ether)sys ->reached(Yh guestFn_move_ether)sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Safe).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe move_initialized Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Visit)Stable Route)).
exact(Y5q input ctxt s0 k st D Visit).
Qed.
End QcVS.
Module QHx.
Import QS4 QcVR QY9 QOR Qda.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import QjC Qbl1 Qbl2 QBK Qbfi QTd Qyx QbZK QE2 Qb3 Q1d Q0u Qbl4 QFw QFh Qat QT QD4 QU QcK Qan Qah Qvg Qni QaE Qgy QQ QbO Qa9 QfH Qt5 Qod Qac Qai QdH Qaf QJ Qb0 QmG QTr QcVS QnN QY QN Qdm QG Ql9 QcIh Qay Qbx Qae Qak QEJ QbMY Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem YiUD input ctxt initial k ws item L en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya5 start ws ->YsA log L item ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yh9 en bs tx msg fence first sender) -> (YcL bs recipient \/Yh9 en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Step fin/\account_snapshot en fin bs tx.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycc en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
refine(proj1(_:P fin)).
apply(Ygsb en fin P value M(conj(conj Initial(Yji en bs tx))(conj Live(fun X V=>V))));[| | | | |exact Whole].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ycg en x y bs tx Snap(Y0s x y bs tx(f_equal fst Same)Domain Byte))].
apply(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yuh x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ycg en x y bs tx Snap(Y9S x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxq x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yh9 z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycc z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(Y9Q input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhrI input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfm z bs key \/Yfr z tx 8 20 key/\Yfr z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yec z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q0u.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygl z bs tx key Ix Look).
- right;exact(Ygs6 z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ycg en z y bs tx(Yd3 en x z bs tx eq_refl Snap) (Y3n input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiQv input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiUC input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ynz en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/Yh9 u bs tx msg fence first key)).
{ destruct(YL7 en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:YoB tx key \/Yh9 u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgxI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiUB bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ycg en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))).
Qed.
Theorem YiUE input ctxt initial k ws item L en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya5 start ws ->YsA log L item ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yh9 en bs tx msg fence first sender) -> (YcL bs recipient \/Yh9 en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Step fin.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
exact(proj1(YiUD input ctxt initial k ws item L en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient D Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap)).
Qed.
End QHx.
Module QcVT.
Import Qda.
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
Import QCN Qjr QBK QA3 QIJ QIh QdU Qb3 Qih Qgf QeB Qat QT Qag QU Qaw Qan QaF QaV Qah Qa8 Qni QaE Qxn Qce Qbg QQ Qa9 Qac Qai Qdh Qaf QsM QJ Qb0 Qaj QmG QFC QHx QY QN Qdm SiteTracker QG Qay Qbx.
Import QEF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiUF input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya5 start ws ->YsA log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->Step t/\account_snapshot en t bs tx.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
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
exact(YiUD input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YHm _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem YiUG input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya5 boot ws ->YsA log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiU1 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "move_ether").
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeg s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgnH input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(FromY:Step z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ycg x y z bs tx(Yd3 x x y bs tx eq_refl(Yji x bs tx))(proj2 FromY))). }
exact(YiUF input ctxt initial k s ws item items address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgU x y bs tx msg fence first key(Ya3 x y bs tx msg fence first eq_refl)SR)RR(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QcVT.
Module Qsx.
Import QrB.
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
Import Qjr QcC QBK QdU QJN Qat Qb1 Qd5 Qnn QaF QbR QbI Qah QaE Qhy Qqe QQ QbF Qac Qai QJ Qb0 QcVK QcVM QmG QcVT QFC QeK QN Qar Qdm Qau QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUH input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ya5 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcK s ev b len \/Yop ws item b len)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) ->YiTs s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Yz s lower.
Proof.
intros builder D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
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
assert(Gap:YsA log inner item).
{ intros b0 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
assert(SepRows:forall q,List.In q inner ->Yau(YcK s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size(or_introl A)). }
refine(YiU2 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(YiUG input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiU5 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiU3 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.
Theorem YiUI input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ya5 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcK s ev b len \/Yop ws item b len)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) ->YiTs s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Yz s lower.
Proof.
exact(YiUH input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)).
Qed.
End Qsx.
Module QcVU.
Import QrB.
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
Import Qlt QYy QdU QJN Qat Qb1 Qja Qfb Qd5 QaF QbR QbI Qah QaE Qhy Qqe QQ QbF Qac Qai QJ QeG QmG QcQ3 QcVF Qov QlL QJx Qgz QwJ QfL QeK QN Qau QG Qae Qsx QsP QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUJ input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->YuH s ->Ys2 s msg ->YsS s bs tx msg fence first ->Yfk s t bs tx msg fence first ->YfX bs pl rows n bo arr tx log buf msg fence first s frames ->rj_inv s ev rec tail l bs tx msg fence first t/\ YfX bs pl rows n bo arr tx log buf msg fence first t frames/\Yqr s t.
Proof.
intros D start builder frames U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order Stack Owner Move Head.
destruct(YiHL input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order)as(H&R).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)as(_&ws&old&_&Work&_&_&_&Cache&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
split;[exact R|].
refine(YiTt s t ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb Chain Nest X Ptr Stack Owner Order Move H R _ _).
- refine(YEb s bs pl rows n bo arr tx log buf msg fence first frames ws old kb Head _ C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I b len Item;exact(conj(Full ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros item address inner Place Rows Sep High.
assert(Writers:YiTs s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Yz s lower).
{ refine(YiUI input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Work _ _ _).
- exact(proj1(proj2 Head)ws item(proj1(proj2 Place))).
- intros q I d size b len[A|A]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact A]|exact Seg].
+exact(Sep q I d size b len(or_intror A)Seg).
- intros b len A;apply(High b len);exists ev,rec;split;[now left|exact A]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After Yz s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcS s ev rec(proj1 X))ltac:(rewrite Run;exact Time) (conj Rows Place)Writers Run)as((Nxt&Post) &_).
exact(conj Post Nxt).
Qed.
End QcVU.
Module QcVV.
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
Import QbWc QbR QaG Qkt QqA QbF Qwk Qh3 QAk Qab QcRt Qov Qgw Qgz QwJ QfL QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Theorem YiUK(start s t y:S)lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb:Yl y=Yl t ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->YuH s -> (qbb s ev rec t \/YWx start s s t ev rec tail lower) -> (forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x) -> (~YE t ev ->~YIx t) ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s((ev,rec)::tail)) ->Yip bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros End Chain Nest Pack Order Route Cells Fresh Bundle.
pose proof(proj2(YiL8 start s t lower ev rec tail root stack _ Chain Nest Pack Order(YiMp s ev rec tail Chain)Route Cells Fresh))as Back.
intros e r rest(E&R&Ch).
assert(Ct:YaI t e r rest).
{ rewrite(f_equal(@globals 64 _)End:globals y=globals t)in E,R.
exact(conj E(conj R(YhJ y t e r _(eq_sym(f_equal(@memory 64 _)End))Ch))). }
apply(YgL bs pl rows n bo arr tx log buf msg fence first t y _ End).
exact(YiOc t bs pl rows n bo arr tx log buf msg fence first _ ws kb _ Bundle(Back e r rest Ct)).
Qed.
End QcVV.
Module QcVW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb Qe5 Qb3 QcM Qat Qja Qd5 QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QbI Qah Qkt QqA Qbr QaR QQ QbF QjO Qac Qh3 QaA Qb9 QJ Qab QeG QcR2 QcR1 QcRs QcVV Q6n Qov QlL QcRf QcRe QcRr Qgw Qgz QwJ QfL QeK QN QG Qap Qas.
Import Qkf QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiUL(a u:S)bs pl rows n bo arr tx log buf msg fence first:=exists ws kb X,Yjh a bs pl rows n bo arr tx log buf msg fence first ws kb X/\ forall tag,Ydh tag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh tag u bs pl rows n bo arr tx log buf msg fence first ws kb X.
Theorem YiUM input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live Aux:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiL6 start head lower ->YiL4 start head lower bs tx msg fence first Live ->YiKn start head lower bs tx msg fence first Live Aux ->YiKl start head lower bs tx msg fence first Live Aux ->forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Live x ->Aux x ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) -> ~YbE(dec_clock x)y j ->y=Ykr(dec_clock x)u pc -> ~Ye5 a op ->List.In(w2n op)YfP ->List.In(w2n op)YoZ ->Y7 a ->w2n bs<=w2n log -> (forall root stack ev rec tail l ws kb,YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (qbb a ev rec u \/YWx start a a u ev rec tail lower) ->Y1r a u ev rec tail ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->forall stamp,Ydh stamp a bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa a((ev,rec)::tail)) ->Ydh stamp u bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa a((ev,rec)::tail))) ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y/\ YiUL a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Launch Quiet Paid Create x y j Past On Run Next Time Lx Evidence Bank W(Full&Floor&Own&Order&Store)pc u op a Pc Site Fetch Call NC EndFull No I Byte Arena Before Action.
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
assert(Handlers:Y97(w2n op)Yz a a ev rec tail).
{
destruct((N.eqb(w2n op)244||N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind Arena ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241||N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[YoZ List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr Arena ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value Arena ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YiJc(w2n op)Yz a a u ev rec tail l bs tx msg fence first Ca Xa(YBY x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites&Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte Arena ev rec tail root stack C Exec Nest Buf)as(By&Route).
pose proof(YiJa start a u ev rec tail lower(YI _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
destruct(Yim input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hb).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)as(_&ws&old&_&_&_&_&_&Cache&_).
assert(End:Yl y=Yl u)by(rewrite EndFull;reflexivity).
enough(Init:Yjh a bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa a((ev,rec)::tail))).
{ destruct(YiQ2 bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa a((ev,rec)::tail))a u Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key))as(Post&Motion).
refine(conj _(conj(YiQ0 x a u y eq_refl End Motion)_)).
2:{ exists ws,kb,(Yoa a((ev,rec)::tail)).
exact(conj Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key)). }
exact(YiUK start a u y lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb End Ca Nest(proj1(proj2 Xa)) (YEW x a eq_refl Order)Route Cells Fresh Post). }
refine(YEb a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain Before Cache).
destruct(YBY x a bs tx msg fence first eq_refl Own)as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item) (Yzm x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
Qed.
End QcVW.
Module QcVX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbwl Q5O Qbg6 Qcz Qzr QT Qd5 QaF Qbp QfE Qbm QaN QbO QbF Qbd QcO5 Qai QJ Qab Qaj Q8r QcR3 QB8 QlS QY QN Qar QG Qld Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YiUN input ctxt s0 k lower(a u:S)op ev rec root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a -> (forall e pre,reached Yz a(Yh(Yax op))e ->Yl e=Yl a ->evaluate(before_mark Yb4(Yh(Yax op)),e)=(None,pre) ->YiV pre ev) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->QcO5.paid_ready h(Yax op)) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->forall pre rr,evaluate(before_mark Yb4(Yh(Yax op)),h)=(rr,pre) ->YaZ rr ->YPD a pre ev) -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->evaluate((Yh(Yax op)),h)=(r,y) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,YeP a p b len ->forall x,YA b len x ->memory y x=memory a x) ->YiJd op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room Ready Prefix Heap h y r At Eq Eval Flow.
assert(Kind:Yax op=guestFn_op_callcode \/Yax op=guestFn_op_call)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Eval)as Le.
assert(Rows:forall target v en,caller_path Yb4 target v(Yh(Yax op))h ->reached(Yh(Yax op))h Ybm en ->Yx en=Yx v ->YFr v en ->YA8 en).
{ intros target v en Path Hit Same Addr.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
exact(Y5j _ _ h pre v en Exec Hit Data(eq_trans Same(eq_sym Data))Addr(Ready h At Eq pre v target Exec Path Data)). }
destruct(YhFE input ctxt s0 k lower a h y(Yax op)r ev rec root stack tail l hp ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) (proj1(or_comm _ _)Kind)Nest X Hp Hi(fun pre rr E L=>YiJf a pre ev(Prefix h At Eq pre rr E L))Rows(fun pre E=>Room h pre At Eq E)Eval Flow)as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End QcVX.
Module QcVY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU Qbwa QNU Qzr Qb1 QT QkW QbZ QaF Qao QaG QfE QbI QV6 QDV Qqe Qqf QQ Qac QWy QcO2 QcMD QcO4 QcMF Q1E QcO3 QVb Qai QJ Qab Qaj QB8 QY QaL QN QG QdY QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiUO input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->evaluate(YeD op,e)=(None,pre) ->YiV pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(Yey a e ev rec Data Ex)as Se.
pose proof(Yed a e ev Data Pb)as Be.
assert(Ae:Y7 e)by(unfold Y7,YaH in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:rjbL e ev rec e)by exact(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)).
pose proof(evaluate_decls_functions _ guestAst s0 D)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Root.
assert(Kind:exists bnd,(Yax op=guestFn_op_call/\bnd=YE9) \/ (Yax op=guestFn_op_callcode/\bnd=cc_bnd)).
{ destruct Op as[->| ->];[exists YE9;left|exists cc_bnd;right];split;reflexivity. }
destruct Kind as(bnd&Kind).
refine(proj2(YiBs e pre ev rec _ bnd Kind Me Fr Gap _ Ie Exec)).
intros site f args B Wm Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Run Fl.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YGx start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap Ix Enter Run Fl)|].
exact(YhEy start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Run Fl Fits). }
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiBp input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6b input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiBr input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLY op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|Al]].
- exact(YiBm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst f;destruct Op as[->| ->].
+exact(YiBl input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
+destruct Kind as[(Bad&_)|(_& ->)];[discriminate Bad|discriminate B].
Qed.
End QcVY.
Module Q3Z.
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
Import QjC Qbf Qc22 Qc29 Qc1w QKa QLm QT QU Qan Qah Qgy QQ Qac Qai QJ QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUP sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YlM en z bs tx msg fence first sel.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run.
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
pose proof(proj2(YhOF sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y5T en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YiN en y last _ _ _ _ _ sel(YiN en x y _ _ _ _ _ sel(Yph en x _ _ _ _ _ sel eq_refl)Keep) (YhNz y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Q3Z.
Module Q3k.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qwd Qc20 QbOP QKa QdU QNU Qzr Qb1 QZ QT QU Qoo QbZ Qan QaF Qao QaG QfE QbI Qgy QaU Qqe QsJ QEZ QQ Qac QWy Q1E QVb Qai Qaq QJ Qab QcPS QcOh QnN QY QaL QN QG Qak QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiUQ sel input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs ->Yd2 x bs pl rows n bo arr tx log builder msg fence first -> (YiDX x bs tx key \/Yec x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->YlM x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiT x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
refine(YiN x en z _ _ _ _ _ sel(Yph x en _ _ _ _ _ sel eq_refl)_).
destruct Query as[Query|K].
2:{ destruct(Ygl en bs tx key(proj2(proj2 Ien)) (YCn x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(YhO5 sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz(proj1 Ien)Floor key Tx Bl Arg). }
assert(Q:YiDX en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YoG x en _ _ _ _ eq_refl Tx)(YoG x en _ _ _ _ eq_refl Bl)). }
exact(YiFW sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Q Arg Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiUR sel input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs -> (op=241 \/op=242) ->mapped h ->YH ev ->YE h ev ->reached(YeD op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd2 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yj h ev 112=panSem.Word pm/\ Yfxz ev(pm+n2w 32)%w/\ Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\ Ycv bs tx msg fence first x addr) ->YlM x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5N op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiUQ sel input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma YiUS sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YlM x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YsY a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiUR sel input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)).
Qed.
End Q3k.
Module QcVZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QKa QNU Qzr Qb1 QT Qp0 QU QLX QbZ QaF Qao QAE QfE QaU Qqe QsJ QQ Qac QcME QRG Qai Qaq QJ Qab Qaj Q3k QY QN QG Qak QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiUT sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeD op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yah res ->YlM v fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YsY a u e v fin Yb4 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6c site=true).
{ unfold Yi6c;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi6n _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(YX9 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiUQ sel input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key D U Saved(reached_trans _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcVZ.
Module QcVa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd QKa QdU QNU Qzr Qb1 QT Qp0 QkW Qoo QLX QbZ QaF Qaa Qao Qcd QAE QfE QbI QaU Qtj Qqe QsJ QQ QbO QjG Qac Q1D QWy Qai Qaf Qaq QJ Qab Qaj Q3Z QcVZ Q3k QY QaL QN QG Qak QLi QhX Qas Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiUU sel input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeD 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->YlM x fin bs tx msg fence first sel.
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
exact(YiN x inner fin _ _ _ _ _ sel(Yph x inner _ _ _ _ _ sel eq_refl) (YiUP sel input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _ D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma YiUV sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YlM x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YKG f W Ne Nw);contradiction.
- intros x p ls rt r z At En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiUS sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiUT sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiUU sel input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcVa.
Module QcVb.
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
Import Qwd QKa Qzr Qb1 QT Qp0 QkW QLX QbZ QaF Qao Qcd QAE Qbp QfE QaU Qqe Qqf QQ QbO QjG QRG Qai Qaq QJ Qab Qaj QcRm QY QN QG QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiUW sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->forall x p ls rt r z,reached(before_mark Yb4(Yh f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YlM x z bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0.
refine(YiKx sel input ctxt s0 k lower a u e x0 ev rec Yb4 _ site f args bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(YX9 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcVb.
Module QcVc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd9 Qwd Qbd8 Qc23 QKa Qbd5 QTq QbS8 Qb1 QT Qp0 Q0t QLX QbZ QaF Qao QAE QfE QaU QsJ QQ QF0 QbS7 Qac QcMC QbFf Qaq QJ Qab QcRn QY QaL QN QCE Qak QLi QbS6 QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiUX sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Ysf(YeD op)e P ->forall site x args p ls rt,reached(YeD op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->YlM x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgR9 op Op)as(Cut&Only&Scan&_).
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:Ysf(YMl op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi6V op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6X op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGe(set_locals ls(dec_clock x))ev).
{ destruct(wmark(Yhs op)site)eqn:Mk.
- apply Yg9N in Mk;subst site;destruct Here as(_& <-).
apply(Y8D x ev ls Fe(proj1 Px));exact(Y8X x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgRB op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgZy price_site price_leaf Y30 price_leaf_closed _ _(proj1(YgaD op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgaJ op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(YiL0(paid_tail op)_ e mid x(Yhs op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(YgaD op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y8X x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr&Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in*.
exact(YiN x en t _ _ _ _ _ sel(Yph x en _ _ _ _ _ sel eq_refl) (YhO8 sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx(YoT x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4D(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcVc.
Module QcVd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QX4 QC9 Qwd QbYb Qc1z Qc1w Qbbt QKa QdU QLm QQh Qzr Qb1 QT QkW Qav QbZ QaF Qao Qcd QAE QfE QbI QfJ Qbm Qqe Qqf QQ QjG Qac QWy Q0Q Qai Qaq QJ Qab Qaj QcVa QcVb QcVc QcP1 QcR7 QY QaL QN QG QdY QLi QhX Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUY sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->forall pre r,evaluate(YeD op,e)=(r,pre) ->YaZ r ->YlM a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>YlM a y bs tx msg fence first sel).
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
{ intros x z D0 Lx;exact(YiN a x z _ _ _ _ _ sel Lx(YhNz x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YgQK a ev ev ev ev ev ev rec q Fr Gap Cls Hand Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:YTa a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgZ Yb4 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiJn start x z a site' ev rec args p ls rt out q CodeStart Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(YiN a x z _ _ _ _ _ sel Lx(YhO4 sel start x z ev rec site' args p ls rt out bs tx msg fence first CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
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
+refine(YiN a x z _ _ _ _ _ sel Lx _).
destruct(classic(name=strlit "warm_address"))as[->|Nw].
*destruct Lay as(_&_&Ix0&Handles).
refine(YiUX sel a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Me Fe Fr Ex Arena RM Links W1 W2 _ Cb site x args p ls rt At Here Enter out z Eval Good).
exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix0)Links W1 W2) (conj Ix0 Handles))).
*destruct Wm as[Wr|Other].
-- exact(YiUW sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wr Ne Nw Here x p ls rt out z At Ix Enter Eval Good).
-- refine(YiUV sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args(or_intror Other)Ne Nw _ _ Here x p ls rt out z At Enter Eval Good);destruct Other as[->|[_ ->]];intro Bad;discriminate Bad. }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell)) (Yph a e _ _ _ _ _ sel Eq)) (conj(Yed a e ev MG Pb)Ah)).
Qed.
End QcVd.
Module QcVe.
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
Import Qwd Q5O Qbg6 QdU Qzr Qb1 QZ QT QbZ QaF Qao QfE QbI QaU Qqe Qqf QaN QQ Qbd QcO5 Qai QJ Qab Qaj QcVd QcPC QcP1 QcOK QeK QlS QaL QN Qar QG QhX Qas Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiUZ input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->paid_ready e(Yax op) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r -> (forall en mid,reached(Yh(Yax op))e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->YA8 en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeD op,e)=(None,pre) ->caller_path Yb4 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Yx en=Yx v ->YFr v en ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeP a ptr b len ->forall q,YA b len q ->memory mid q=memory en q) ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeP a ptr b len ->forall q,YA b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(owns&R&Chain)Ready Run Flow Success ptr z InP b len Seg q InQ.
destruct(Chain ptr z InP b len Seg)as(Own&Floor).
pose proof R as(hp&_&_&_&Hp&_&Lim&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo&Hi).
assert(Loc:YSL ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);change(w2n Yy)with scratchStart in Lim;lia. }
assert(Mem:memory e=memory a)by exact(f_equal(@memory _ _)Fe).
enough(Keep:Yj t q 0=Yj e q 0).
{ unfold Yj in Keep;rewrite(proj1 WORD_ADD_0),Mem in Keep;exact Keep. }
refine(proj1(YiEq q 0 e t ev rec op r Op Me Fr Gap Loc _ Ready Run Flow _)).
- intros pre rr Pre Good.
split;[exact(proj1(YiE9 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0),Mem.
exact(proj2(YiUY(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre rr Pre Good owns R)b len q Own Logic.I Floor InQ).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Success en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ).
Qed.
End QcVe.
Module QcVf.
Import Qbj Qac QbO QaG Qld Qc2I QGQ Qbfy Qdm QcNQ QcVe QY Qaj.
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
Import Qwd Qbg6 QdU Qzr Qb1 QT QbZ QaF Qao QfE QbI QaU Qqe QaN QQ Qbd QcO5 Qai QJ Qab Qaj QcVd QcPC QcP1 QeK QlS QaL QN Qar QG QhX Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiUa input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->sourceBase<=w2n bs -> (forall pre v tgt,evaluate(YeD op,e)=(None,pre) ->caller_path Yb4 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Ybw pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YghG e pre ev bs tx msg fence first) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeP a ptr b len ->forall q,YA b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Base Carry Run Flow.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
refine(YiUZ input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain _ Run Flow _).
- intros pre v tgt Pre Path Data.
destruct(Carry pre v tgt Pre Path Data)as(Tables&Journal&Key).
exact(YZ3 e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ.
destruct(Carry pre v tgt Pre Path E1)as(Tables&Journal&Key).
pose proof(YVB e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(reached_trans _ _ _ _ _ _ Rl Hit)as At.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Call))as Time.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P Time Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
destruct Chain as(owns&R&Ch).
destruct(Ch ptr z InP b len Seg)as(Own&Floor).
pose proof(proj1(YiUY(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
rewrite(f_equal fst Same:memory en=memory pre).
refine(proj2(YhOX pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>True)input ctxt s0 k lower en mid D U P Root Same De Be _ Base Tables Journal Keys Entry Dt Bt owns Rp)b len q Own Logic.I Floor InQ).
unfold Ybm;rewrite Call;exact Time.
Qed.
End QcVf.
Module QcVg.
Import QcVf QIp Qt9 Qku Qan QbO Qc2I QGQ Qbfy Qdm QcNQ QcVe QY.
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
Import Qwd Qbg6 QdU Qb1 QT QbZ QaF Qao QfE QbI QaU Qqe QaN QQ Qbd QcO5 Qai QJ Qab QcVd QcPC QcP1 QeK QlS QaL QN Qar QG QhX Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiUb input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeP a ptr b len ->forall q,YA b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run Flow.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
refine(YiUa input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain(N.le_trans _ _ _ Base(proj1 Lay))_ Run Flow).
intros pre v tgt Prefix Path Data.
refine(YiEB input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix _).
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
unfold YeD in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia.
Qed.
End QcVg.
Module QcVh.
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
Import HostMemory.
Import Qwd Qbfy QdU Qku Qb1 QZ QT QbZ Qd5 QaF QcNQ QaG QfE QbI Qah Qbm Qqe QQ QbO QbF Qbd Qac QcO5 Qai QJ Qab QcR2 QcVX QcVY QcVg QcPC QcP1 Qt9 Q8r QcR3 QIp QeK QY QaL QN Qdm QG QhX Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiUc input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->forall pre rr,evaluate(YeD op,h)=(rr,pre) ->YaZ rr ->YPD a pre ev) ->Y97 op Yz a a ev rec tail.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Cells.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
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
assert(All:YiJd op a ev rec tail).
{ refine(YiUN input ctxt s0 k lower a u op ev rec root stack tail l D U P Site Body Low Op Nest X Arena _ Ready Cells _).
- intros e pre Rl Fe Prefix.
exact(YiUO input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix).
- intros e y r Rl Fe Run Flow.
refine(YiUb input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail y r D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run _).
destruct Flow as[(v0& ->)|(err& ->)];[exact Logic.I|reflexivity]. }
split.
- intros h y r At Eq Run;exact(All h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Stack:YaB y ev rec).
{ pose proof(path_mapped _ _ _ _ M At)as Mh.
refine(proj2(YiEr h y ev rec op _ Op Mh Fr Gap _(Ready h At Eq)Run eq_refl _)exn eq_refl).
- intros pre rr Pre Flow.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory a)).
rewrite Slot.
exact(YiE9 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site At Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Flow).
- intros en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(reached_trans _ _ _ _ _ _ At Inner)as Hit.
destruct(YiA8 input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Hit)(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body ReturnG))ReturnG)as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent. }
destruct Stack as((V&C&E&_) &_).
exact(conj V(conj C(conj E(All h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcVh.
Module QcVi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import extra.
Import alist.
Import QcLP Qbf QT QU Qoo QaF Qao QbFD Qbp Qah QaU QcLQ Qkt Qtp Qqf QsJ QQ QbO Qac QT5 Qai Qaq QJ QY Q2Z QaL QN Qb9q QkG QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition Y82 root(e o:S)ev rec site f args:=forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.
Theorem YiUd input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YS9 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3g x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfXs input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
exact High.
Qed.
Lemma YiUe input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->Y82(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3l input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiUd input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Yp9 o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YiUf input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8p(set_locals ls(dec_clock x))) ->Y82(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3W input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YJZ input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcVi.
Module QZm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd QdU QNU Qzr Qb1 QT Qp0 QkW QLX QbZ QaF Qaa Qao Qcd QAE Qbp QaG QfE QbI QS7 Qtj Qqe QsJ QQ QbO QjG Q1D QWy QRG QcMD QcMF Q1E QVb Qai Qaf Qaq QJ Qab Qaj QcVi QcRh QcRi QY QaL QN QG QLi QhX Qas Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiUg(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->Y82(before_mark Yb4(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiUe input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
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
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YiUh(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->Y82(before_mark Yb4(Yh f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
refine(YiKq input ctxt s0 k lower a u e o ev rec Yb4 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6P input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma YiUi(o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev -> (Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->Y82(YeD op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YeD op)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi6b input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter). }
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(Yg9I input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here Seeds x p ls rt r z At Ix Enter Run Fl).
- exact(YiKs _ e o ev rec site args Me Fr Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiUf input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLY op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(YiUh o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(YiUg o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QZm.
Module QcVj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QX4 Qwd QbYb QdU Qzr Qb1 QZ QT QkW Qav QbZ QaF Qaa Qao Qcd QfE QbI QfJ Qbm Qqe Qqf QQ QjG Qac Q0Q Qai Qaq QJ Qab Qaj QZm Q8r QcR7 QY QaL QN QG QdY QhX Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUj input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->forall pre r,evaluate(YeD op,e)=(r,pre) ->YaZ r ->YPD a pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 e).
{ unfold Y7,YaH in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qlt.Yfk a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgQK a ev ev ev ev ev ev rec q Fr Gap Cls Hand(fun _=>True)(fun _ _ _ _=>Logic.I)e pre _ r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &_) &B&A)Enter Eval Good.
assert(Keep:YTa a ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgZ Yb4 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
exact(YiJn start x z a site' ev rec args p ls rt out q CodeStart Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good).
- assert(Wm:Ydx Yic name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaS _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
destruct(YiUi x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &K).
destruct Watch as(_&Bank&Slot).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(K q(proj1(proj2(proj2 Cls))))Slot)]].
assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply K.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(Bank base cap E F). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))Logic.I) (conj(Yed a e ev MG Pb)Ah)).
Qed.
End QcVj.
Module QcVk.
Import QcRf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QsC QdU FrameIterationWork Qa5 Qah Qbr QaR QQ QaI QbF Qac Qji Qai QJ Qab QjP Qd7 QcVh QcVj Qk0 QqM Qjp Qj1 QY QaQ QN Qht QG QdY QlX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiUk input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->YB1 start lower -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns/\Yjv head msg owns) ->YiKn start head lower bs tx msg fence first Live(fun x=>You bs tx msg fence first x/\Ypo head bs msg x).
Proof.
intros D start U P At Paid RootAt Heap x y j Past On Run Next Cut Lx(Keys&Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yed x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail C Keys Saved).
- refine(YuT head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuU head bs msg x ev rec tail Targets C Missing). }
pose proof(YfD bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(Yo5 bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)as(_&Links&W1&W2).
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
refine(YiUc input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U P Site Body Low Lop Nest X Arena Lay Links W1 W2 Pb Tables Targ Chain Jname _ _).
- intros h AtH En pre Prefix Time.
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Pb Arena h pre AtH En Prefix Time))).
- intros h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(YiUj input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))Eq Fr Gap Ex Arena Lay Links W1 W2 Pb Tables Targ).
Qed.
End QcVk.
Module Qqv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QiK Qg8 QoX Qat Qa5 Qbr QaR QaI Qai QJ Qab QcRs QiH QjP Qq1 QcRf QcRe QcVk QcRr QqM Qjp Qj1 QaQ QN Qht QG QrG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y1s(start:S)lower:=forall head bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop),let Active:=fun x=>Live x/\YhO start head bs pl rows n bo arr tx log buf msg fence first Live x in let Aux:=fun x=>You bs tx msg fence first x/\Ypo head bs msg x in reached QG.entry_call start driver head -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns/\Yjv head msg owns) ->YB1 start lower/\YAV start lower/\Ym4 start lower/\ YiL6 start head lower/\YiL4 start head lower bs tx msg fence first Active/\ YiKn start head lower bs tx msg fence first Active Aux/\ YiKl start head lower bs tx msg fence first Active Aux.
Lemma YiUl input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YB1 start lower ->YAV start lower ->YiBT start lower ->Yg98 start lower/\Qq1.payment_rejected start lower ->Y1s start lower.
Proof.
intros D start U P Warm Paid Cr Launch Dispatch head bs pl rows n bo arr tx log buf msg fence first Live Active Aux At Source.
assert(RootAt:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Active x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ intros x Past _ _(H&Head);exact(proj2(proj2(proj2 Head))Past H). }
pose proof(fun x(H:Active x)=>Source x(proj1 H))as Heap.
refine(conj Paid(conj Cr(conj Warm _))).
refine(conj(YiL7 input ctxt s0 k head lower D U P At Launch Dispatch)(conj _(conj _ _))).
- refine(YiL5 input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P _).
intros x Past On Time H;pose proof(proj2(proj2(proj2(proj2(RootAt x Past On Time H(dec_clock x)eq_refl)))))as J.
exact(conj(proj1 J)(proj1(proj2 J))).
- exact(YiUk input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Paid RootAt Heap).
- exact(YiKm input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Warm Cr RootAt Heap).
Qed.
End Qqv.
Module QcVl.
Import Qtk Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QQ7 Qbbt QbYe QbYd QbYk QT Qfb QbZ QaF Qao QaG QGa Q6L QaE QbK QaU QbDy Qbm Qqf QaN QQ QbO QjG Qac Qai Qb9 Qqr QJ Qab Qaj QmM QfL QlC QY QN QG Qld Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUm input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot s x bs tx in(forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre) -> (forall pre en mid,evaluate(Ydz(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybm en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->YsJ pre t ev ->Layout t/\Ycp t).
{ intros pre((Ex&_) &_) (L&Snap)Tail.
destruct(YkJ pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylk pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[split|exists ev,rec;auto].
+exact(YiQ5 cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L).
+exact(Ycg s pre t bs tx Snap(YiQo cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path)). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfQX op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP L(ex_intro _ _ eq_refl) (One eq_refl))as(Pin&Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(One eq_refl)Pin) (Yd3 s mid t bs tx(One eq_refl)Snap)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YgQN en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YgQT h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t/\Ycp t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfQY op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L);exact(Reject t LiveP L(Y0c t ev)). }
destruct(Prefix pre None Run I)as(LiveP&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywj input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(YgQZ h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End QcVl.
Module QcVm.
Import Qtk Qda.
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
Import Qbdn QbdZ Q4j Qbmw Qbeg Qbn6 QT QbZ Qan Qao Qbj QbR QfE Qah QaE Qqf QQ QbF Qbd Qac Qqr QJ Qaj QfL Qpv QlC QY QN QG Qld Qae Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUn input ctxt s0 k op(h pre en mid:S)ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh(Yax op))h -> (op=244 \/op=250) ->evaluate(Ydz(Yh(Yax op)),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh(Yax op))h Ybm en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->YH ev ->w2n rec+104<=w2n ev ->Ypu en ev rec ->YaI en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yn mid stop ->aligned 3 stop ->w2n stop<=w2n Yy ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot pre mid bs tx.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack&_) &_&Arena)Fr Sep Log Cs N Hz Al Lim Front Before After LayoutPre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:Y7 en).
{ unfold Y7,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(Yey pre en ev rec(eq_sym Data)Stack)as St.
pose proof(YgbY en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YgcD en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygwb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_&q&address&items& (_&Cache) &_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(Ygeb en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygwu input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
split.
- refine(YJu cacheTag pre mid top stop bs pl rows n bo arr tx log buf msg fence first ws kb X Htop Hz Al(conj Growth Lim)Dom Byte _ Before After Mem LayoutPre).
intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- exact(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre mid top LayoutPre Htop Dom Byte Mem).
Qed.
End TrackCache.
End QcVm.
Module QcVn.
Import Qda.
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
Import Q4j QZ QT Qhv QbZ Qd5 Qan QaF QbR QfE QaE QaU Qbm Qqf QQ QbF Qbd Qai Qb9 QJ Qab QcVl QcVm QfL QlC QY QN QG QiA Qae Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUo input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot s x bs tx in(forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\(result=None ->Yj pre ev 88=Yj s ev 88)) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_&_&Chain)N Inv Hp Layout Prefix.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YiUm cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&_);exact(conj Bank Q).
- intros pre en mid E Data At Args Launch Live(Q&Snap) (v&Ret)Fin.
destruct(Hp v Ret)as(stop&Ptr&Al&Max).
pose proof Live as((Ex&Obs) &_).
pose proof(Yey pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Ypu en ev rec).
{ intros p Cell;apply(YQo s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite<-(proj2(proj2(Prefix pre None E I))eq_refl).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaI en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yqp s en ev rec _ _ Chain(proj1(YqF _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yn mid stop)by(change(Yn(Yl mid)stop);rewrite<-Fin;exact Ptr).
destruct(YiUn cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X D(reached_trans _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N End Al Max Front Before After Q)as(Pin&Post).
exact(conj Pin(Ycg s pre mid bs tx Snap Post)).
Qed.
End TrackCache.
End QcVn.
Module QAC.
Import Qtk Qda.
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
Import alignment.
Import Parameters.
Import QnD QC9 QOG QGb QQh QZ QT Qd3 QbZ Qd5 Qan QaF Qaa Qao Qcd QbR QfE QbI QaE QaU QfJ Qbm Qqf QQ QjG QbF Qac Qai Qb9 Qaq QJ Qab Qaj QmM QcVn QfL Qud QlC QN QG QdY QkI Qae Qas Qad Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUp(s:S)ev rec i:YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec -> (i=88) ->let a:=(ev+n2w i)%w in YmL ev rec a/\Ye3 ev rec a/\YNz ev a/\ w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.
Local Opaque evaluate Yi guestAst.
Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\YpO h x ev).
Definition YWo(x:S):= ((Ylk h x bs tx msg fence first ev rec(ev+n2w 88)%w/\Extra x) /\Yad x ev/\Y7 x) /\ record_words h x rec.
Definition YiUq(root:prog 64)site f args:=forall x p ls rt rv z,reached root h site x ->YWo x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->YWo z/\Qda.account_snapshot x z bs tx.
Lemma YiUr f0 pre r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->Y7 h ->Layout h -> (forall site f args,Ydx Yic f=true ->YN site f args ->YiUq(Ydz(Yh f0))site f args) ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\Layout pre/\Qda.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiUp h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Qda.account_snapshot h x bs tx).
assert(Move:forall x y,Ypk x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yvv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_&Dom&Byte&Low).
exact(Ycg h x y bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylk h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y7 pre) /\ record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
exact(conj(conj(conj Wz(conj ExtZ(Ycg h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yji h bs tx)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
Lemma YiUs input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s -> (forall site f args,Ydx Yic f=true ->YN site f args ->YiUq h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydz(Yh f0))site f args) -> (Layout t/\Qda.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Wr.
refine(YiUo cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp _).
intros pre result E Fl.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Ah:Y7 h)by(unfold Y7,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
destruct(YiUr h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap(Yey s h ev rec MG(proj1 Inv))Before After(Yed s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr E Fl)as(L&Q&Snap&Log).
refine(conj L(conj(conj Q(Ycg s h pre bs tx(Yd3 s s h bs tx Eq(Yji s bs tx))Snap))_));intro;rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
Qed.
End TrackCache.
End QAC.
Module Q1m.
Import Q3x Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 Qyx QYz QeY QTq Qbn0 QHa QFh Qat QZ QT Qcq Qao QaE QaU QsJ Qmf QQ QJ QAC Qls QN Qau Qak Qad Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUt(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:let builder:=BuilderKeyBuffer buf in mapped x ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykx x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGe(set_locals ls(dec_clock x))ev ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\Qda.account_snapshot x z bs tx.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key(((Wx&Layout&High) &Bf&Ga) &Rx).
pose proof(proj1(proj2 Wx))as St.
destruct(YiUp x ev rec 88 Fr Gap St eq_refl)as(K&_&Unt&Lev&Cell).
set(a0:=(ev+n2w 88)%w)in*.
assert(Clear:YeN ev rec a0).
{ refine(conj K(conj Unt(conj Lev _)));unfold a0;split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Layout as(Rt&item&address&items& (Placed&Cache) &Gaps&Loc&High0&Saved&Sep).
assert(Seed:Yvl x bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)ev rec a0 x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y6q x bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)x z ev rec a0 args p ls rt r M Fr Gap Clear Before After Seed Enter Body Fl Key)as(((Pres&Stack&Bank&Keep) & (R&C) &_) &BG).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D en z ex(proj1 M)Body). }
pose proof(proj1(proj1 St))as Act.
pose proof(YPH x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)as Ry.
pose proof Ry as(a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA en bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj en ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
pose proof(QHa.warm_address_above en z ev a hp addr rv Fr M Act S168 Row Hp Lim Arg Body)as Above.
assert(S152:Yj en msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
split.
2:{ exact(Ycg x en z bs tx(Yd3 x x en bs tx eq_refl(Yji x bs tx)) (YiS1 en z ev bs pl rows n bo arr tx log builder msg fence first a addr rv Fr RM M Act S168 S152 Arg Body)). }
split.
2:{ exact(Yq7 h x z rec Rx(YS6 x z ev rec St Gap Above)). }
split;[|exact BG].
split.
- split;[exact(YqH h x z _ _ _ _ _(proj1 Wx)Pres)|].
exact(conj Stack(conj Bank(eq_trans Keep(proj2(proj2(proj2 Wx)))))).
- split.
2:{ intros q End;rewrite<-(High q End);apply Above;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;change(w2n Yy)with scratchStart;lia. }
destruct(Pres X Rt)as(more&T&Inc).
split;[exact(Yet z bs tx msg fence first X more T Inc)|].
exists item,address,items;refine(conj(conj _(C ws item kb Cache))(conj Gaps(conj Loc(conj High0(conj(R items Saved)Sep))))).
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Low&Top).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Bound;apply(Ygwg en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M Act Fr Ry Arg Body Low Top q);lia.
Qed.
Lemma YiUu(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:let builder:=BuilderKeyBuffer buf in mapped x ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykx x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGe(set_locals ls(dec_clock x))ev ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key Inv.
exact(proj1(YiUt h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r M Fr Gap Before After Root Enter Body Fl Key Inv)).
Qed.
End TrackCache.
End Q1m.
Module Q1S.
Import Qat QOR Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QhU Q3V QYz QqN QZ Qag QiP Qaa Qao QzK QaE QaU QQ Qir QxQ Qaq QJ QAC Qpv QN Qds QG Qae Qak Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUv(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t/\Qda.account_snapshot x t bs tx.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R&Sx&Bank&Cell) &Layout&High) &Bf&Ba) &Rx).
pose proof(Yq7 h x t rec Rx(Y57 start x t site ev rec args p ls rt r Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl))as KeepRec.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split.
2:{ pose proof Layout as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_).
refine(Y3u x t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom Be _).
intros a _ End _ _;apply Low;exact End. }
split;[|exact KeepRec].
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 \/i=168 \/i=176 ->Yj t ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split;[|exact(conj Bz Az)].
split.
2:{ split.
- pose proof Layout as(_&item&address&inner& (_& (hp&Ptr&Al&Max&_) &_) &_).
assert(Pt:Yn t hp)by(unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr).
refine(YJu cacheTag x t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al(conj(N.le_refl _)Max)Dom Be _ Before After _ Layout).
+intros key[<-|[<-|[<-|[<-|I]]]].
4:exact(Yap _ _(proj1 ws_pointer_after_init) (Ydb,u) (proj1 M)eq_refl _ _ Body).
4:apply K;cbn in I|-*;tauto.
all:match goal with|- FLOOKUP _ ?key=_=>destruct(proj1(Forall_forall _ _)expand_counter_frame key ltac:(cbn;tauto))as(Closed&Ok);exact(Yap key YdF4 Closed(Ydb,u) (proj1 M)Ok _ t Body)end.
+intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia.
- intros q End;rewrite<-(High q End);apply Hz;[lia| |];intro E;subst q;rewrite Off in End by lia;lia. }
split.
- refine(YqH h x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(YtW x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|rewrite<-Cell;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
Lemma YiUw(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After Inv.
exact(proj1(YiUv start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After Inv)).
Qed.
End TrackCache.
End Q1S.
Module QcVo.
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
Import alignment.
Import Parameters.
Import QT QkW Qd5 Qan QaF Qcd QbR QfE QbI QaE QaU QQ QbO QjG QbF Qac Qai Qb9 Qaq QJ Qab Q1S QAC QfL QlC QY QG Qae Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUx input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->reached(Ydz(Yh f0))h site x ->YN site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->Q x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Q z/\Qda.account_snapshot x z bs tx) -> (Layout t/\Qda.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q Wr.
refine(YiUs cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args Name Here x p ls rt rv z Visit Ix Enter Body Good.
destruct(YgZ YgO _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply YmZ in Name;cbn[Yic List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiUv cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(reached_trans _ _ _ _ _ _ Hit At)Ix Enter Body Good(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcVo.
Module Q1F.
Import Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt Qbd5 Qbd7 Qb3 QTq QbYt QIk Qat QbS8 Qb1 QZ QT Qp0 QcLr Q0t Q3j QLX QcLs QbZ Qd5 Qan QaF Qaa Qao Qcd QAE QbR QfE QbI QaE QcMB QaU Qqe QOQ Qqf QQ QbO QjG QbF QF0 QbS7 Qac Qai Qb9 QbFf Qaq QJ Qab Qaj Q1m QcVo QAC QcRj QcRn QfL QlC QY QaL QN QG Qae QCE QBB QLi QbS6 QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiUy(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P) ->forall site x args p ls rt,reached(Ydz(Yh f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yga x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ YGe(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi4w op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi4v op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGe(set_locals ls(dec_clock x))ev).
{ destruct(wmark(Yhs op)site)eqn:Mk.
- apply Yg9N in Mk;subst site;destruct Here as(_& <-).
apply(Y8D x ev ls Fe(proj1 Px));exact(Y8X x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgR1 op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgZy price_site price_leaf Y30 price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi4v op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site YfZ9 price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(YiL0(YdF1 op)_ z mid x(Yhs op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(Yga6 op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y8X x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
Lemma YiUz input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 -> (forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Ycc x z bs tx msg fence first/\Layout z/\Qda.account_snapshot x z bs tx) -> (Layout t/\Qda.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:YgC op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y9Y input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiUx cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YiUy s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiUt cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydx Yic f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiKt input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycc x z bs tx msg fence first/\Layout z/\Qda.account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yo by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YqH h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
change(reached(Ydz(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(YTT input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Q1F.
Module Q0J.
Import QOR QY9 Qda.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QxN Q0e QLm Qb3 Qat Qb1 QT QU QDS Qoo Qd5 QaF Qao QbR QfE QbI Qah QaE QaU QS7 Qtp Q1l Qqe QOQ Q2F Qqf QEZ QQ QbO QbF Qac Qai Qb9 QJ Qb0 Qeq QgS Qab Q1F QmM Q4R Q4S QfL Qpv QY QaL QN QG Qay Qae Qak QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiV0 input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Yjn ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->YLs ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(Yjn,ex)=(Some(panSem.Return v),ef) ->Ydh cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycc ex ef bs tx msg fence first/\ Ydh cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
split.
{ intros own R;exact(proj1(YiKw X input ctxt s0 k ex ef v lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run own R)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Layout:=fun x:state 64 HostMemory.HostMemory=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(Y31 ex ef v(fun y=>rjbL ex ev rec y/\Layout y/\account_snapshot ex y bs tx)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx&Fx&Snap);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|exact(Ycg ex x y bs tx Snap(Y0s x y bs tx(f_equal fst E)Dom B))].
refine(YiQ5 cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx&Snap);split;[exact(Yi39 x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop& [H Ptr Al Bounds _ _ Dom B Keep] &Keys&_).
split.
2:{ pose proof Fx as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&A&_) &_) &_).
refine(Ycg ex x y bs tx Snap(Y9S x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Keep a End). }
refine(YJu cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached Yjn ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi35 input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yp9 ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (YdY ex en _ _ eq_refl Idx)Order eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ destruct(proj2(YiS9 cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X D Sys(reached_trans _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work(ex_intro _ target(conj Sponge(conj Order(conj(conj(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (conj(YjB ex en _ _ eq_refl Cache)(YdY ex en _ _ eq_refl Idx))) (conj eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz&Wz).
exact(conj Lz(Ycg ex en z bs tx(Yd3 ex ex en bs tx eq_refl(Yji ex bs tx))Wz)). }
exact(conj W(conj Buf(Yg9H input ctxt s0 k lower en z ec _ D U P Re Yi36 Yi37 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiV1 input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Ycc x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yi)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
destruct Enter as(vs&_&Found&_).
enough(Post:Ycc en z bs tx msg fence first/\Layout z/\account_snapshot en z bs tx).
{ exact(conj(Yfa x en z _ _ _ _ _(Ya3 x en _ _ _ _ _ eq_refl)(proj1 Post)) (conj(proj1(proj2 Post))(Ycg x en z bs tx(Yd3 x x en bs tx eq_refl(Yji x bs tx))(proj2(proj2 Post))))). }
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiS9 cacheTag input ctxt s0 k lower s en z rv bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Reach U P Lz KeyGap After Work Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiV0 input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Yi38 en z ex C Eval).
Qed.
Lemma YiV2 input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Ycc x z bs tx msg fence first/\Layout z.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
destruct(YiV1 input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res&Post&_).
exact(conj Res Post).
Qed.
Lemma YiV3 input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 -> (Layout t/\Qda.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena builder RM Lay Links W1 W2.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiUz cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 _).
exact(YiV1 input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap).
Qed.
End TrackCache.
End Q0J.
Module QcVp.
Import Qxx Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsC Qfk Qat Qd5 QaF FrameIterationWork QbU QbR QbI Qah QSl QQ QbF Qac Qh3 Qji Qai QJ QgS Qab Q0J QeG QmM Qgw Qgz QfL QqM QvL QaQ QN QG QdY Qae QlX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiV4 input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybg(YaX(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Yl y=Yl u ->YZ y bs tx msg fence first owns ->receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->Yip bs pl rows n bo arr tx log buf msg fence first x ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->Y7 a ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop&_&_&_&Ptr&Al&Max&_) (_&_&Before&After&AW&Core&_&Journal&_)Store Chain N Inv Buf Arena K Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM&Links&W1&W2).
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(YwU input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct Chain as(E&Cur&Spill).
assert(Ca:YaI a ev rec tail)by exact(conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;right;now right).
refine(YiRt cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YiV3 cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed(Yed x a ev eq_refl Buf)Arena RM Lay Links W1 W2).
intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yn(Yl t)stop);rewrite<-(Fin v R),<-End;exact Ptr.
Qed.
End TrackCache.
End QcVp.
Module QcVq.
Import QS4 QcVR Qtk Qda QEF.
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
Import ListNotations.
Import QjC QgW QUl Qbl1 QBK Qbfi Qbf8 Qyx QGC QdU QE2 Qb3 Q1d QFh QeB Qat QT QD4 QU Qan QaF Qah Qvg QQ QbO Qt5 Qod Qac Qai QJ Qb0 Qab Qaj QcRE QTr QmM QfL Qpv QnN QY QN Qar Qdm QG Qay QcTd QhU Qag Qa8 Qm0 QdV QcR Qj3 QiT QlY Qbg QaV Qaf.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiV5 sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot YeB d ->reached YeB d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YJ _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached YeB d p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG boot))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y5q input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y7F input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiQx input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiK5 s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycc g z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YXe input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Ycf g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
pose proof(YiK5 g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ Yfm g bs ca \/Yfr g tx 8 20 ca/\Yfr g bs 72 20 ca).
{ destruct(Yw7 bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Ygl g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiQv input ctxt initial k lower YeB d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items ca val ws item kb D Origin Map Root(reached_trans _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ycg s g z bs tx(Yd3 s s g bs tx E(Yji s bs tx)) (Y3n input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Snap).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Ycf z u _ _ _ _ _ _(fun X H=>proj1(Yxq z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C StableJ Path)), <-(proj2(Yaj _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiQx input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ycg s z u bs tx Snap(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YJu cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(ReadTx:YoB tx ca \/Yci u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
destruct(YgxJ u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)as(_&_&_&_&Move&_&Early).
assert(Gap:YsA log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiUB bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)boot u last v ca inner ws item kb Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YHm _ _ _ _ _ _ _ Ku)Body)as(Slast&Rend&Cend).
split;[|exact(Yd3 s last t bs tx End(Ycg s u last bs tx Su Slast))].
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
split;[exact(Move sel RT)|].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
Theorem YiV6 sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in Ya5 boot ws ->w2n(YD bs)+64<=w2n log ->let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc3 Yd7 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(YiV5 sel ws kb input ctxt initial k st s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D Init(reached_trans _ _ _ _ _ _ From Rd)U P M I Addr K J Floor Call Time Seed).
Qed.
End TrackCache.
End QcVq.
Module QcVr.
Import QcVq Qda Qtk.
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
Import Qbw QY8 QgW QxL QdU Qb3 QeB Qat QT QU QkL Q4Z QB0 QcMm Qyq QcMd Qla QaF Qao Qbp QaE QaU QsJ QQ QbO QfH Qac Qai Qaq QJ Qb0 Qab QcNW QcTe QcRT QBc QcTp QcOf QmM QcOg QfU QY QN Qdm SiteTracker QG Qay.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiV7 sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhQ root h(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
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
destruct(YiV6 cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ycg a x z bs tx Snap(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx))Step))).
Qed.
Theorem YiV8 sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in Q t \/exists m last,reached YbT en Yc4 m/\Q m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last/\ (exists child,YIZ m child msg) /\ (forall site args,YN site(strlit "increment_nonce")args ->YhQ(before_mark Ytf Yc4)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y73 en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbT en Yhq w ->YiDS msg a w ev).
{ intros w At;exact(proj2(YiDU input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbT en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YIZ h child msg).
{ intros branch h At Kind;refine(YiDR msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDT msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiV7 sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiRR cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r D Work Before After U P Site R Body Low M Gap Sender Arg Key Link Init(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce Yc4 m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End TrackCache.
End QcVr.
Module QcVs.
Import QcVq Qda Qtk.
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
Import QgW QLm Qcz QuH Qat QBZ QjN Qku Qlm QqG QT QU QkL Q7s Q4Z Qyq QcLW QkW Qaw Qla QaF Qao Qbp Qah QaE QaU QDn Qbm QaN QQ QfH Qac Qai Qgq Qaq QJ Qb0 Qab Qaj QcRV QBc QcVr QcOT QmM QfU QY QN QkG SiteTracker QG Qay QTF Qox.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ytf Yc4).
Lemma YiV9 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhQ(before_mark mark body)h(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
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
split;[|exact(Ycg a x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(YiQ5 cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YC1 x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.
Theorem YiVA sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in Q t \/exists h z w last v,reached YbT en Yc4 h/\Q h/\Yl t=Yl z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yio w/\Q w/\ evaluate(Yio,w)=(v,last) /\Yl t=Yl last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiV8 cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaZ v ->Q pre).
{ intros pre v Prefix Good.
refine(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h pre _ v YUJ YiCu Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiV9 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ytf Yc4 site args D Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ytf(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w Yc4 h/\ reached YbT en(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq Yio(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YEy _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After z t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre w Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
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
End TrackCache.
End QcVs.
Module QcVt.
Import Qtk Qda.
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
Import alist.
Import extra.
Import Qlt QbdG QC9 QTd Qbcx Qbcw Qbcs QGb QcM5 Qan Qao QbI QaE Qcm QQ Qac QfL Qpv QN Qae Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiVB(x:S):= (((Ylk e x ev ev ev ev ev ev rec watch/\ (Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot e x bs tx)) /\ Yad x ev/\Y7 x) /\record_words e x rec).
Lemma YiVC second early:w2n rec<=w2n watch ->mapped e ->Yb5 e Yc2 Yc1 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y5X(creation_cut early second)e(YiVB).
Proof.
intros Level M Layout Floor Fe Gap Front Before After.
apply YgZk;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as((((_&Cell) &Ix&Snap) &Buf&Ga) &Words).
destruct(YgYj x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
assert(Iz:Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YJu cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qlt.Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
assert(Sz:Qda.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ycg e x z bs tx Snap(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz Sz))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgaY e en second _ M Layout(YgZZ early second e en f args Visit))as ScratchE.
destruct(YgZn en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(YgZl x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgZm entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi5y entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi5z entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End QcVt.
Module QcVu.
Import Qtk Qda QS4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qlt QBJ QGC QdU Qat QZ QT QcLz QcLy QcM4 QcM8 Qoo Qan QaF Qaa Qao Qah QaE Qgy Q4F Qqf QsJ QQ Qa9 Qt5 Qod Qac QT5 Q0p Qai Qaq QJ QbD Qb0 QcVt QTr QcPS QmM QnN QY QN QkG QG Qak.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVD sel q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcQ(creation_prefix false)e(YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Seed&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi3W input ctxt s0 k lower a u e x ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5W start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(YsY a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi5V start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YJZ input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key/\ Yfm c bs key \/Yfr c tx 8 20 key/\Yfr c bs 72 20 key).
{ destruct(Yw7 bs tx msg fence first c key Key(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygl c bs tx key(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YpH c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left]. }
destruct(YiQw input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Time)as(Post&Next).
split.
2:{ exact(Ycg e x z bs tx Snap(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx)) (Y3n input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor(proj1 Ic)key Mode Addr))). }
split.
+exact(proj1(YiFW sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yw7 bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End QcVu.
Module QcVv.
Import Qtk Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QBJ Qbbt Qbcs QdU QQh Qat QcM8 QkW Qaw Qd3 Qd5 Qan QaF Qao QbI Qah QaE QaU QfJ QbEz Qcm Q4F Qbm Qtj Qqe Qqf QQ Qa9 QbF Qac Qai Qaq QJ Qb0 Qab Qaj Q1S QcR8 QcVu QcVt QmM QAC QcR7 QfL Qud QY QN QG Qri Qas Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma expand_create_bundle sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec q ->YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiJn start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiJp start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(YiUp x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:Yfk x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(YiUv cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as((((_&Stored&_) &_) &_) &Step).
assert(Empty:Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cz)(conj Stored(Ycg e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.
Lemma YiVE sel ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeN ev rec q ->Ye3 ev rec q ->cellP e ev rec q(memory e q) ->YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot e x bs tx).
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap);split.
- exact(Yvv cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ycg e x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)). }
refine(YgZa e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiVC cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiVD cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfk e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(Yji e bs tx)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma YiVF sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Ydh cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target pre r Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YkJ e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydy in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YiVE sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap) &_) &_).
exact(conj Stored(Ycg a e pre bs tx(Yd3 a a e bs tx Ea(Yji a bs tx))Snap)).
Qed.
End TrackCache.
End QcVv.
Module QcVw.
Import Qda Qtk.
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
Import QZZ QgW QzQ QKa QdU QGb QLm Qat QZ QU QkL QcMY Q4Z QWZ Qyq Qd5 Qla Qan QaF QbI Qah QGa QaE QaU QfJ QSL Qbm Qtp Qtj Qqe QQ QbF Qac Qai Qcp QJ Qb0 Qab Qaj QcOl QcRB QBc QcVs Q6w QcVv QtP QmM QBa Q8r QfL QeK QY QN QG Qay Qri Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiVG sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->w2n(YD bs)+64<=w2n log ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YJH d e ev rec ->evaluate(YfF d,e)=(r,t) ->Yah r -> (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) -> (forall w last v,reached Yz a Yio w ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->evaluate(Yio,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Ydh cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot w last bs tx) ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot a t bs tx.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain(_&_&Setup)Run Flow Sender Child.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YiVF cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target)as EarlyB.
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
destruct(EarlyB pre None Pre Logic.I)as(Bpre&Spre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(Yd3 a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(YbT,en)=(rr,mid) ->Yah rr -> (Ydh cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot a mid bs tx) /\ (Ya6 mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(YiVA cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Journal(conj Init(conj Ben Sen))BodyRun Good)as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:Yq1 rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiDf input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1 Live))))Call Rest F)as Launch.
split;[|right;destruct Cases as[(_&Ret)|(_&Err)];auto].
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct(Child w last v(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Iw Launch Test ChildCase)as(Blast&StepChild).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Blast) (Yd3 a last mid bs tx Exit(Ycg a w last bs tx(proj2(proj2 Iw))StepChild))). }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+destruct(Step _ Throw eq_refl)as((Pin&Snap) &_).
exact(conj(pinned_frame cacheTag mid t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Pin) (Yd3 a mid t bs tx Back Snap)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWZ.frame_set_var mid _ val _).
assert(Out:Ydh cacheTag w bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot a w bs tx).
2:{ exact(conj(pinned_frame cacheTag w t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back(proj1 Out)) (Yd3 a w t bs tx Back(proj2 Out))). }
destruct(Step _ Call Logic.I)as((Bmid&Smid) &Alt).
pose proof(Yd3 a mid post bs tx F Smid)as Spost.
pose proof(pinned_frame cacheTag mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Bmid)as Bpost.
destruct Alt as[St|[E|(ex&E)]].
*assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr(YiC mid post ev rec(f_equal(@Yx HostMemory.HostMemory)F)St)Tail Go)as Refund.
exact(conj(YiQ5 cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Refund Bpost) (Ycg a post w bs tx Spost(YiQo cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel post w Bpost Refund))).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t post w _ Hs Tail)as(ret& ->).
split;[|exact(Yd3 a post w bs tx ltac:(rewrite(QGa.started_skip post w ret Hs Tail);reflexivity)Spost)].
exact(pinned_frame cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After ltac:(rewrite(QGa.started_skip post w ret Hs Tail);reflexivity)Bpost).
*discriminate E.
Qed.
End TrackCache.
End QcVw.
Module QNw.
Import Qtk Qda.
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
Import QDI Qbez QxH QFp QbnA Qat Qci Qag Qch Qaw QcK Qan Qao QaG Qah Qcg QaE QgF QQ Qgk QU5 QdD Qaf Qaq QJ QbD QfL Qpv QY QN Qdm QG Qkp.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiVH input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p(fun u=>(Ready u/\Step u) /\account_snapshot p u bs tx)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Before After site args Here x b ls rt r y At((Init&Old) &Snap)Enter Run Flow.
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
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YZV x y(strlit "run_precompile")args YhM ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgD en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yab _ _ _ D)as Base.
assert(Pure:Yg2 YhM=true)by(vm_compute;reflexivity).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base) (YhM,en)Hit Pure _ _ Run(Y1d r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below.
destruct Old as(_&item&address&inner& (_&Cache) &_).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
exact(Ygx4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above Below Run Flow).
}
split;[|exact(Ycg p x y bs tx Snap(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep))].
split.
- exact(Ygf9 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here x YhM ls rt r y At Init Enter Run Flow).
- refine(YJu cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr End Align Span Dom Byte _ Before After Keep Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(Yap _ _ Cl(YhM,en)C B _ _ Run).
Qed.
End Prologue.
End TrackCache.
End QNw.
Module QNx.
Import Qtk Qda.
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
Import QDI QbXE QbXG QxH Qbeu QFp Qbew Qat QfK QT Qag Qch QcK Qjd Qaa Qao Qjt QaG Qah QaE QaU QQ Qac QdH QjS Qzi QdD QbBw Qaf Qaq QJ QbD Qaj QfL Qud Qpv Q0I QY QN Qdm QG Qkp.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiVI input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y/\account_snapshot x y bs tx.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Low.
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
}
split;[|exact(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep)].
refine(YJu cacheTag x y hp top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Align Span Dom Byte _ Before After Keep Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(Yap _ _ C(Yh guestFn_emit_transfer_log,x)(proj1 Mx)B _ _ Run).
Qed.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma YiVJ(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygf5 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(Yvv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.
Lemma YiVK input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t/\account_snapshot p t bs tx) -> (forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p(fun u=>Both u/\account_snapshot p u bs tx)site(strlit "run_precompile")args) ->Both z/\account_snapshot p z bs tx.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygf4 as Check.
set(Tracked:=fun u=>Both u/\account_snapshot p u bs tx).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte(Ix&Sx);split;[exact(YiVJ x y Eq Dom Byte Ix)|].
exact(Ycg p x y bs tx Sx(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y(proj2 Ix)Dom Byte(fun a _=>f_equal(fun d=>fst d a)Eq))). }
refine(Yu9 prologue p Tracked Data YHj _ Mp _ Check p r z(reached_root _ _)(conj Init(Yji p bs tx))Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5F f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At(Prev&Sx)Enter Body Good.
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
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
destruct(YiVI input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F Before After TablesX(proj2(YiVJ x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body)as(Pin&Snap).
split;[split;[|exact Pin]|].
+exact(Ygf1 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(Ycg p x y bs tx Sx(Ycg x(set_locals ls(dec_clock x))y bs tx(Yd3 x x(set_locals ls(dec_clock x))bs tx eq_refl(Yji x bs tx))Snap)).
Qed.
End Prologue.
End TrackCache.
End QNx.
Module QNm.
Import Qtk Qda.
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
Import QhU QT Qag QfX Qhj Qcl Qaa QbL Qao QaG QaE QbK QaU QQ QdD QJ Qab QmM QfL Qud Qpv QrL QN QbAl Qlw QzL Qae.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(bs pl rows n bo arr tx log buf msg fence first kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step:=(fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Lemma paid_start_frame(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After). Qed.
Lemma YiVL(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z/\account_snapshot en z bs tx) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot s t bs tx.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before/\account_snapshot s before bs tx).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
destruct(Keep en z _ Site Entry B Logic.I)as(Pin&Snap).
exact(conj(paid_start_frame z before S0 Pin) (Yd3 s z before bs tx S0(Ycg s en z bs tx(Yd3 s s en bs tx Entry(Yji s bs tx))Snap))).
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
destruct(Yup st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
destruct(Keep en z _ Site Entry B eq_refl)as(Pin&Snap).
pose proof(paid_start_frame z st Hst Pin)as Init.
pose proof(proj1 Init)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Hu:Yn u hp)by(unfold Yn;rewrite Keys by(left;reflexivity);exact H).
split.
2:{ refine(Yd3 s u before bs tx Res(Ycg s st u bs tx(Yd3 s z st bs tx Hst(Ycg s en z bs tx(Yd3 s s en bs tx Entry(Yji s bs tx))Snap)) (YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X st u hp Init H D Byte _))).
intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
apply(paid_start_frame u before Res).
refine(YJu cacheTag st u hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H Hu Al(conj(N.le_refl _)Lim)D Byte _ Before After _ Init).
+intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
4:exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,st)(proj1 Mst)eq_refl _ _ Hand).
4:exact(Keys _(or_intror(or_introl eq_refl))).
4:exact(Keys _(or_intror(or_intror(or_introl eq_refl)))).
all:set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt"));refine(Yap _ allow _((Yh guestFn_frame_exception),st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Pre as(R&Prev&Snap).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
}
split;[|exact(Yd3 s last t bs tx End(Ycg s before last bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X before last Prev D Byte Low)))].
apply(paid_start_frame last t End).
apply(Yvv cacheTag before last bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Prev].
exact(conj G(conj D(conj Byte Low))).
Qed.
End Prologue.
End TrackCache.
End QNm.
Module QNy.
Import Qda Qtk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QBK QKx Qb3 QFw Qgf QeB Qat QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QaU QQ QbO Qa9 Qac Qai Qbn Qdh QdH QdD Qzj Qaf Qaq QsM QJ Qb0 QHx QY QaQ QN Qar Qdm QG Qay Qbx Ql9 QEF.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YiVM buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Ydh cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya5 start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yh9 en bs tx anchor fence first sender) -> (YcL bs recipient \/Yh9 en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->YZ t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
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
assert(Lift:forall key,YcL block key \/Yh9 en block tx anchor fence first key ->YcL block key \/Yh9 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YoM en m _ _ _ _ _ _ Preserve K)]. }
intro Rt.
assert(Input:Ydh cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yvv cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YsA j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(YiUD input ctxt s0 k ws item inner m t v lower buf address(Yrz tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as((Next&Post) &Snap).
split;[|exact(Ycg en m t block tx(Y3W cacheTag block pl rows n bo arr tx j buf anchor fence first ws kb X en m Old Dom(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same))Snap)].
split;[exact Rt|].
exists item,address,inner;exact(conj Post(conj Gap0(conj JGap(conj High(conj Next Sep))))).
Qed.
Theorem YiVN buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Ydh cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya5 start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yci en bs tx anchor fence first sender) -> (YcL bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->YZ t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
exact(YiVM buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To(YHm _ _ _ _ _ _ _ SR) (YHm _ _ _ _ _ _ _ RR)).
Qed.
Theorem YiVO buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Ydh cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya5 start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yh9 en bs tx anchor fence first sender) -> (YcL bs recipient \/Yh9 en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->YZ t bs tx anchor fence first X ->Step t.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT.
exact(proj1(YiVM buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT)).
Qed.
End TrackCache.
End QNy.
Module QcVx.
Import Qtk Qda.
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
Import QDI QgW QxL QJO QMD QKB QJP QA3 QMn QFp QdU Qb3 Qr2 QeB Qat QZ Qhg QT Qag QcP QU QE8 Qch QcK Qjd Qan QaF Qaa QbL Qao Qbj QaG Qah QaE QbK QQ QbO Qac Qai QAl Qaf QAI QJ Qb0 Qab QKJ QBc QNv QmM QNw QNx QNm QNy QBa QfL Qud Qpv QY QN QkG Qdm QG QIb Qae Qba Qa0 Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiVP input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Ycv bs tx msg fence first entry recipient ->Step final/\account_snapshot entry final bs tx.
Proof.
intros D start U P R Work Front Before After Bundle Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YiVL cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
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
pose proof(YhOU input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A)Key)as Rel.
pose proof(pinned_frame cacheTag entry p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Bundle)as Initial.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YiVK cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YiVH cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Before After))).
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
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(YiVN cacheTag buf ws X kb input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit Work Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A)Key site s args b ls rt Reach Here Enter outcome t Call Good(proj1(Rel site s args b ls rt Reach Here Enter outcome t Call Good X(proj1 Initial))))as(Pin&Snap).
split;[split;[|exact Pin]|exact Snap].
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma YiVQ ws kb sel input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log buf msg fence first m v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a Yfw z ->YYQ z ev rec m(n2w 2) ->YiX z(strlit "csnap"::YfT) ->Y7 z ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z ->Ywk z msg ->evaluate(Yfw,z)=(Some(panSem.Return v),last) ->Ydh cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot z last bs tx.
Proof.
intros D boot builder Work Front Before After U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena((Bank&_&_&Ix&_) &Bundle&Previous)Launch Eval.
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
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbJ _ _ _ _ At);symmetry;exact(YbJ _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Id:YnX entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold Ygg;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydh cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiVP entry bs pl rows n bo arr tx log buf kb ws sel msg fence first input ctxt s0 k lower entry final child cr m sender ca out D U P(reached_trans _ _ _ _ _ _ Site At)Work Front Before After Placed Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Id)Journal Sent To SenderEntry(or_intror Ke))as(Fin&Snap).
assert(Dlast:memaddrs last=memaddrs final)by(now rewrite Dl,Df,De).
assert(Blast:be last=be final)by(now rewrite Bl,Bf,Be0).
assert(Older:forall q,w2n q+8<=scratchStart ->memory last q=memory final q).
{ intros;now rewrite(f_equal fst End:memory last=memory final). }
split.
- exact(Yvv cacheTag final last bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj(f_equal snd End)(conj Dlast(conj Blast Older)))Fin).
- refine(Ycg z entry last bs tx _(Ycg entry final last bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel final last Fin Dlast Blast Older))).
refine(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z entry hp Bundle H De Be0 _).
intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(YJu cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia.
Qed.
End TrackCache.
End QcVx.
Module QcVy.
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
Import ListNotations.
Import Qez QaD QgW Qbl1 Qblq QBK Qbnj Qyx Qbfa QbnH QFh Qat QZ QT QU QcLL QcLK QaF Qah QaE QQ Qac QJ Qab Qaj QcVO Qkf QcTf Qda QY QN Qar Qdm Qau QG Qay QaT Qae QbA Qa0 Qaz.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YiVR(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros builder M Before After I A K Run(R&item&address&L& (Placed&Cache) &Gap&J&High&Rows&Sep).
split.
2:{ rename M into Map,I into Ready,A into Addr,K into Safe.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YpX in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh created_row TxRows Member)as(pre&stored&post&TxRowsEq& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yq stored))in Stored;change(Yj s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(YlX s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yq row))by(change(Yj(Yl en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
pose proof(Yeg s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx HostMemory.HostMemory)Entry)(f_equal(@memaddrs 64 HostMemory.HostMemory)Entry)(f_equal(@be 64 HostMemory.HostMemory)Entry)Ready)as LiveE.
refine(Yd3 s fin(empty_locals mid)bs tx Exit(Ycg s en fin bs tx(Yd3 s s en bs tx Entry(Yji s bs tx))_)).
exact(YiR0 en fin bs pl rows n bo arr tx log builder msg fence first created_row(Yq row)value(proj1 LiveE)Member Ce Me T(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj K(conj V Body)))))). }
destruct(YUr s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_&Move&_).
split;[exact(Move sel R)|].
destruct(Ygtx s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)L ws item kb addr ret M Before After I A K Rows Cache Run)as(Next&Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(Ylq s ws bs item(proj1 Cache)Placed))as Base.
apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(YgyH s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.
Theorem YiVS input ctxt initial k d(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot Yz d ->reached Yz d(Yh guestFn_destroy_storage)s ->w2n(YD bs)+64<=w2n log ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Yci s bs tx msg fence first addr ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Root Path High I K J Run(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as Visit.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(Yi3R input ctxt initial k d s t bs pl rows n bo arr tx log builder msg fence first addr ret D Root Path M I K J Run)as(_&_& (_&Move) &_).
assert(Gap:YsA log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Ylq s ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YX1 input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 I)J)as(Order&Buf&Before&After&Cap).
split;[split;[exact(proj1(Move sel RT))|]|].
2:{ exact(YiU8 bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)boot s t ret inner ws item kb Map Visit Base Span Gap Order High After I Buf Rows Cache Run). }
destruct(YgsU bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)boot s t ret inner ws item kb Map Visit Base Span Gap Order High After I Buf Rows Cache Run)as(Rend&Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
destruct I as(Rm&Idx&Floors&All).
destruct(YgxG s t bs pl rows n bo arr tx log builder msg fence first ret M Rm Idx Floors All Order Buf Before After J Cap Run)as(_&_&_&_&_&Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcVy.
Module QcVz.
Import QcVq QcVy Qda.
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
Import QgW QxL Qbfa QeB Qat QlR QZ QU QcLL QcLK QE8 QcLT Qan QaF QQ QbO Qac Qai QJ Qb0 QcTe QcTq QmM QfL QY QN Qdm QG Qay.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiVT sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(YX1 input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
destruct(YiVS cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&Ab).
destruct(YiVR cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&Av).
destruct(YiV6 cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r D Work HighLog Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia) (pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf&Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(Ycg s a b bs tx(Yd3 s s a bs tx A(Yji s bs tx))Ab)as Sb.
pose proof(Ycg s c v bs tx(Yd3 s b c bs tx B Sb)Av)as Sv.
exact(Yd3 s f z bs tx F(Ycg s e f bs tx(Yd3 s v e bs tx E Sv)Af)).
Qed.
End TrackCache.
End QcVz.
Module QcW0.
Import Qda Qtk.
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
Import QgW QxL Qbfh QKa QeB Qat QZ Qhg QU QcLK QE8 QcLc Qyq QaF Qaa Qao Qah QaE Qtp Qtj QQ QcOY Qac Qai QAI QJ Qb0 Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QmM QBa QfL Qud QY QN QkG QG QIb Qay Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVU sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Ydh cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot w last bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run.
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
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
destruct(YiVT cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin&Snap).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite Bl,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
split.
- exact(Yvv cacheTag z last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj(f_equal snd Data)(conj Dom(conj Byte Older)))Pin).
- exact(Ycg w s last bs tx(Yd3 w w s bs tx Frame(Yji w bs tx)) (Ycg s z last bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z last Pin Dom Byte Older))).
Qed.
Lemma YiVV sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->evaluate(Yio,w)=(None,mid) ->exists child z last rv,reached Yz a Yfw z/\ YYQ z ev rec child(n2w 2) /\YiX z(strlit "csnap"::YfT) /\ Y7 z/\Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z/\ Ywk z msg/\evaluate(Yfw,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last/\account_snapshot w z bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run.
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
destruct(YiVT cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin&Snap).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj(YZj input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO(conj Exit(Ycg w s z bs tx(Yd3 w w s bs tx Frame(Yji w bs tx))Snap))))))))).
{ pose proof(proj1(YX1 input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
split;[|exact(conj Pin(Ycg a w z bs tx Previous(Ycg w s z bs tx(Yd3 w w s bs tx Frame(Yji w bs tx))Snap)))].
refine(conj Iz(conj Q(conj W(conj(YiK5 z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YiN a w z _ _ _ _ _ _ Pack(YiN w s z _ _ _ _ _ _(Yph w s _ _ _ _ _ _ Frame)Step)). }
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
End TrackCache.
End QcW0.
Module QxE.
Import Qxx Qda.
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
Import QdU Qat QZ QT Qd5 Qla Qan QaF QfE QbI Qah QaE Qqe QQ QbF Qac Qai QJ Qb0 Qab QcVw QcVx QcOV QcW0 QtP QcOk QmM QfL QeK QY QN QkG QG Qay Qri QdS QkR Qa0 Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVW sel ws kb root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first buf op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->eval a Yar=Some(ValWord(n2w op)) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot a u bs tx.
Proof.
intros D start builder Work High Front Before After Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(YiRt cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb sel Ma Before After(or_introl Op)Fetch Body _).
intros e t r At Eq Run Flow _.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfF d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(YiD7 input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(Yfo t ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
refine(YiVG cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r D Work Front Before After Seed High Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros w mid v Hit Live Launch Test[->|(ex& ->)].
- destruct(YiVV cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site Hit Body Low Fr Gap Journal Live Launch Test)as(child&z&last&rv&Vis&Bind&Keys&Ga&Lz&SeedZ&Call&Exit&Snap).
destruct(YiVQ cacheTag ws kb sel input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv D Work Front Before After U P Site Body Low Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)as(Pin&Step).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Pin) (Yd3 w last mid bs tx Exit(Ycg w z last bs tx Snap Step))).
- exact(YiVU cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex D Work High Before After U P Site Hit Body Low Journal Live Launch Test).
Qed.
End TrackCache.
End QxE.
Module QcW1.
Import Qxx Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhr QsC Qfk QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbU QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QeK Qls QaQ QN QG QdY QlX Qri Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiVX input ctxt s0 k lower(x u:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X0 owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybg(YaX(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->YZ x bs tx msg fence first owns ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first ->Yip bs pl rows n bo arr tx log buf msg fence first x ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->Y7 a ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X0 ->Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X0/\Qda.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op RuntimeAtX(Tables&_&Before&After&ActWarm&IxLive&CallerLinks&Jname&_)Store C Nest X Buf Arena K Target Chain Ready Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yed x a ev eq_refl Buf)as Pb.
pose proof(proj1 X)as Ex.
pose proof(Yo5 bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)as(_&Links&W1&W2).
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
pose proof Tables as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(YwU input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit)as KeyGap.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct(CallerLinks bs tx Bs Ts)as(Fields&Rows&_).
refine(YiVW cacheTag X0 ws kb root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first buf op D Work KeyGap(proj1 Work)Before After Fetch U P Site Op Call Low Nest X Arena Pb Lay Target Chain Ready _ _ Jname Fields Rows Seed).
- rewrite !Ybs;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c&cr&r&t&_&_&_&_&_& (floor&Access) &L&H).
intros h Ptr.
destruct(YyA a bs tx h msg fence first owns c floor r t(Ya3 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)as(A&_&_&_&Ra&_).
exists r;split;[rewrite A,L;apply Ybs|exact Ra].
Qed.
End TrackCache.
End QcW1.
Module Q23.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd9 Qwd Qbd8 Qbd5 QTq QbS8 Qb1 Qp0 Q0t QLX QbZ QaF Qao QAE QfE QQ QF0 QbS7 Qac QcMC QbFf Qaq QJ Qab QcRn QY QaL QN QCE QLi QbS6 QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Theorem YiVY(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Ysf(YeD op)e P ->forall site x args p ls rt,reached(YeD op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yga x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ YGe(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgR9 op Op)as(Cut&Only&Scan&_).
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:Ysf(YMl op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi6V op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6X op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGe(set_locals ls(dec_clock x))ev).
{ destruct(wmark(Yhs op)site)eqn:Mk.
- apply Yg9N in Mk;subst site;destruct Here as(_& <-).
apply(Y8D x ev ls Fe(proj1 Px));exact(Y8X x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgRB op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgZy price_site price_leaf Y30 price_leaf_closed _ _(proj1(YgaD op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgaJ op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(YiL0(paid_tail op)_ e mid x(Yhs op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(YgaD op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y8X x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
End Q23.
Module Q3N.
Import Qda Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QX4 Qwd QdU Qb3 QNU Qat Qzr Qb1 QZ QT QkW Qav Qd5 Qan QaF Qaa Qcd QAE QbR Qbp QfE QbI QaE QaU Qqe QOQ Qqf QQ QbO QjG QbF Qac QWy QRG Q0Q Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QfL QY QaL QN QG Qae QLi QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiVZ input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeD op)h site x ->YN site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z -> ((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->Ycc x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx) ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QNU.sender_site site=true) ->YiUq cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark Yb4(Yh f0))site f args.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YSY input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Enter Eval Good.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
assert(Visit:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiUv cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix). }
assert(Wm:Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaS _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiVY s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiUt cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
pose proof(reached_trans _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiUi x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycc x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yo by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YqH h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YKG f W Ne Nw).
- intro Kind.
refine(YX9 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Q3N.
Module QcW2.
Import Qda Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QbeU QbeW QQ7 Qbbt Q5O QbYe QbYk Qzr QT Qfb QbZ QaF Qao Qbp QaG Q6L QaE QaU Qbm Qqf QaN QQ QbO Qai Qb9 QJ Qab Qaj QmM QfL QY QN QG Qld Qas Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVa input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s x bs tx in(forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre) -> (forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->rjbL h ev rec pre ->Layout pre ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->YsJ pre t ev ->Layout t/\Ycp t).
{ intros pre((Ex&_) &_) (L&Snap)Tail.
destruct(YkJ pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylk pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[split;[exact(YiQ5 cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L)|exact(Ycg s pre t bs tx Snap(YiQo cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path))]|].
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygdr h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L).
destruct(Reject t LiveP L(Y0c t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(YsJ pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybm,en))as[res z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yge6 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Pin&Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Back Pin) (Yd3 s mid t bs tx Back Snap)).
Qed.
End Loss.
End TrackCache.
End QcW2.
Module QWT.
Import QGb Qtk Qda.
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
Import alignment.
Import Parameters.
Import QnD QC9 QUX QNU QQh Qzr QZ QT QbZ Qao Qcd Qbp QbI QaE Qbm Qqf QQ QjG Qaq QAC QfL Qud QN Qas Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\YpO h x ev).
Lemma YiVb f0 pre r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->Y7 h ->Layout h -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QNU.sender_site site=true) ->YiUq cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark Yb4(Yh f0))site f args) ->evaluate(before_mark Yb4(Yh f0),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\Layout pre/\Qda.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiUp h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Qda.account_snapshot h x bs tx).
assert(Move:forall x y,Ypk x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yvv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_&Dom&Byte&Low).
exact(Ycg h x y bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylk h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y7 pre) /\ record_words h pre rec).
{ refine(YgXO h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
exact(conj(conj(conj Wz(conj ExtZ(Ycg h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yji h bs tx)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
End TrackCache.
End QWT.
Module QcW3.
Import QPE Qda Qtk.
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
Import alignment.
Import Parameters.
Import Q4j Q5O QNU Qzr QZ QT Qhv QbZ Qd5 Qan QaF Qcd Qbj QbR Qbp QaG QfE QbI QaE QaU Qbm Qqf QaN QQ QjG QbF Qac Qai Qb9 Qaq QJ Qab Qaj QmM QcW2 QWT QAC QfL Qud QN QG QdY QiA Qld Qae Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVc input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QNU.sender_site site=true) ->YiUq cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark Yb4(Yh f0))site f args) -> (forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->rjbL h ev rec pre ->Ypu en ev rec ->YaI en ev rec tail ->Y7 en ->QbZ.YaB en ev rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_&_&Chain)N Inv Hp Layout Seed Buf Arena Wr Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Ah:Y7 h)by(unfold Y7,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
assert(Prefix:forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\(Layout pre/\account_snapshot s pre bs tx) /\Yj pre ev 88=Yj s ev 88).
{ intros pre result E Fl.
destruct(YiVb cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap(Yey s h ev rec MG(proj1 Inv))Before After(Yed s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr E Fl)as(L&Q&Snap&Log).
refine(conj L(conj(conj Q(Ycg s h pre bs tx(Yd3 s s h bs tx Eq(Yji s bs tx))Snap))_));rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
}
refine(YiVa cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&_);exact(conj Bank Q).
- intros pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live(Q&Snap).
pose proof(eq_trans Data0(eq_sym Same))as Data.
destruct(Hp v Ret)as(stop&Ptr&Al&Max).
pose proof Live as((Ex&Obs) &_).
pose proof(Yey pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Ypu en ev rec).
{ intros p Cell;apply(YQo s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite<-(proj2(proj2(Prefix pre None E I))).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaI en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yqp s en ev rec _ _ Chain(proj1(YqF _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yn mid stop)by(change(Yn(Yl mid)stop);rewrite<-Fin;exact Ptr).
assert(Heap:YlP pre en).
{ destruct(evaluate_invariants _ _ _ _ E)as(D0&_&B0&_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
refine(conj(eq_sym(f_equal snd Data))(conj _(conj _ _))).
*rewrite D0,(proj2 Mh);exact(proj2(path_mapped _ _ _ _ Mh At)).
*rewrite B0;exact(reached_byte_order _ _ _ _ At).
*intros;now rewrite(f_equal fst Data:memory pre=memory en).
}
destruct Heap as(Glo&Dom&Byte&Low).
assert(Aen:Y7 en).
{ unfold Y7,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)).
}
destruct(Push pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live Log Cs Aen St(ex_intro _ stop(conj End(conj Al Max))) (Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj Glo(conj Dom(conj Byte Low)))Q))as(Pin&Next).
exact(conj Pin(Ycg s en mid bs tx(Ycg s pre en bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre en Q Dom Byte Low))Next)).
Qed.
End TrackCache.
End QcW3.
Module QcW4.
Import Qda Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd Q4j Q5O QdU Qb3 QNU Qat Qzr Qb1 QT QbZ Qd5 QaF QbR Qbp QaG QfE QbI QaE QaU Qqe Qqf QaN QQ QbO QbF Qai Qb9 Qaq QJ Qb0 Qab Qaj Q0J Q3N QcW3 QAC QfL QaL QN QG Qay Qld Qae QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiVd input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeD op)h site x ->YN site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Ycc x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx) -> (forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->rjbL h ev rec pre ->Ypu en ev rec ->YaI en ev rec tail ->Y7 en ->QbZ.YaB en ev rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiVc cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena _ Push).
refine(YiVZ cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- exact(YiV1 cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Names Other;tauto)Sender At Here Reach Bx Old Enter Eval Good Lz).
Qed.
End TrackCache.
End QcW4.
Module Q3q.
Import Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd Qb3 Qat Qzr Qb1 QT Qp0 QkW Qoo QLX QbZ QaF Qaa Qao QAE QfE QaE QaU Qtj Qqe QsJ QQ QbO Qac Q1D Qai Qaf Qaq QJ Qb0 Qab Qaj Q3Z Q3Y QmM QfL QY QN QG Qak QLi QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVe input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeD 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycc x fin bs tx msg fence first/\ Ydh cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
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
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
assert(Keep:Ycc inner fin bs tx msg fence first).
{ intros own R;exact(proj1(YiUP X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _ D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run own R)). }
destruct(YiTx input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)_ ws item items D Site Rp U Saved Lz Floor Before After Work Ien Arg Range(conj Rows Place)Run)as((Next&Post) &Snap).
split;[exact(Yfa x inner fin _ _ _ _ _(Ya3 x inner _ _ _ _ _ eq_refl)Keep)|].
split;[|exact(Ycg x inner fin bs tx(Yd3 x x inner bs tx eq_refl(Yji x bs tx))Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Q3q.
Module Q3r.
Import QS4 Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QgW Qwd QGC QdU Qb3 QNU Qat Qzr Qb1 QT Qoo QbZ QaF Qao QaG QfE QbI Qah QaE Qgy QaU Qqe QsJ QQ Qt5 Qod Qac QWy Q1E QVb Qai Qaq QJ Qb0 Qab QmG QTr Q3k QfL QnN QY QaL QN QG Qak QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVf input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycc x z bs tx msg fence first/\ Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YsY a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5N op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
assert(Res:Ycc x z bs tx msg fence first).
{ intros own R;exact(proj1(YiUQ X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)En Run Fl(proj1 Lay)Ix(or_introl(Yw7 bs tx msg fence first x key Key(proj2(proj2 Ix))))Arg own R)). }
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiT x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)kb ws item items Before After x en eq_refl(conj Rows Place))as(Old&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key/\ Yfm en bs key \/Yfr en tx 8 20 key/\Yfr en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:Yec en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left]. }
left;exact(Ygl en bs tx key(proj2(proj2 Ien))Mode).
- right;exact(YlT en bs tx msg fence first key(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ eq_refl)New)(proj2(proj2 Ien))). }
destruct(YiQw input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Cache Old)Before After(proj1 Lay)Work Mode Arg Run Lz)as(Post&Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(Ycg x en z bs tx(Yd3 x x en bs tx eq_refl(Yji x bs tx)) (Y3n input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Run Lz(proj1 Lay) (proj1 Ien)key Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Q3r.
Module QJp.
Import Qda Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q4j Q5O QdU Qat Qzr Qb1 QT QbZ Qd5 QaF QbR Qbp QaG QfE QbI QaE QaU Qqe Qqf QaN QQ QbF Qac QWy Qai Qb9 QJ Qb0 Qab Qaj QcW4 Q3q Q3r QAC QfL QaL QN QG Qay Qld Qae QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiVg input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev -> (forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->rjbL h ev rec pre ->Ypu en ev rec ->YaI en ev rec tail ->Y7 en ->QbZ.YaB en ev rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiVd cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _ Push).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Names as[->|[-> ->]].
- exact(YiVf cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old).
- pose proof(YSY input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2)as Cbk.
exact(YiVe cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old).
Qed.
End TrackCache.
End QJp.
Module QcW5.
Import Qtk Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW Qwd QHo QGQ QdU Qat Qku Qb1 QT Qd5 QaF Qbj QbR QaG QfE QbI QaE QaU Qqe QQ QbO QbF Qac Qai Qb9 QJ Qb0 Qab QJp Qt9 QAC QIp QfL QY QaL QnA QN Qdm QG Qay Qld Qae Qba QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiVh input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz s(Yh(Yax op))h ->Yl h=Yl(YaY s(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) -> (forall en mid,reached Yz s Ybm en ->lower<=clock mid ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->YZ4 en en bs tx msg fence first ->YgxP en mid rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Journal Fields Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiVg cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros pre v en mid val Prefix(tgt&Path)Data Ret Reach Act Same0 Call End Args Live Between Cs Ga St Stop Len.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEB input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal Fields h Hit Eq pre Prefix Time)as(Tables&Log&Key).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Kind(path_mapped _ _ _ _ Ms Hit)Fr Ev Path Data Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx msg fence first owns R _ _ _ _).
- rewrite D0;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybw en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:YZ4 en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ Stop Len).
refine(YgxR en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Between _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End QcW5.
Module QcW6.
Import Qda.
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
Import QDI QA3 QMx Qc2H QFp QGQ Qb3 Qat QZ QT QaF Qao QaG Qah QaU QQ Qac Qai QdD Qaq QJ Qb0 Qab Qaj QNy QfL Qps QY QaQ QN Qdm QG Qld.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiVi sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz sys ->reached Yz sys Ybm en ->Ya5 start ws ->Step p ->YZ pre bs tx msg fence first X ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybm en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YZ4 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YE entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Step t/\account_snapshot p t bs tx.
Proof.
intros D start U P Sys Main Layout Old Owners Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygi4 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(proj2(YhOV pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E ltac:(rewrite Whole;exact Time)))as Rel.
exact(YiVN cacheTag buf ws X kb input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YE;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)C)site s args body ls rt Reach Here Enter outcome t Run Good(proj1(Rel site s args body ls rt Reach Here Enter outcome t Run Good X Owners))).
Qed.
End Prologue.
End TrackCache.
End QcW6.
Module QcW7.
Import Qtk Qda.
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
Import QDI QHo QFp QbgF QGQ Qbg9 Qat Qjd Qan QaF Qaa Qbj QaG Qah QaE QbK QQ Qac Qai QJ QaW Qb0 Qab Qaj QmM QNw QcW6 QNx QNm QfL Qud Qpv QY QN Qdm QG Qld Qae.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiVj sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz sys ->reached Yz sys Ybm en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n ws ->Ya5 start ws ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YZ4 pre en bs tx msg fence first ->YgxP en t rec ->memaddrs t=memaddrs en ->be t=be en ->Step t/\account_snapshot pre t bs tx.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(Started:Step final/\account_snapshot entry final bs tx).
2:{ destruct Started as(Final&Snap).
assert(LowWord:forall q,w2n q+8<=scratchStart ->memory t q=memory final q).
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
split.
- exact(Yvv cacheTag final t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord)))Final).
- refine(Ycg pre entry t bs tx _(Ycg entry final t bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X final t Final(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord))).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
refine(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre entry hp Prior Ptr0(eq_trans Di Dom) (eq_trans Bi Byte)_).
intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YiVL cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygi6 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YE p child)by(change(YE(Yl p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(pinned_frame cacheTag entry p bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YJu cacheTag pre entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YiVi cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial(proj1 Prior)Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YiVK cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Initial)Body Flow TimeP _(YiVH cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit A Fr Low Front Before After))).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
destruct(Frame site x args body ls rt Seen Here Enter v y Call Good)as(Pin&Snap).
exact(conj(conj(Move site x args body ls rt Seen Here Enter v y Call Good)Pin)Snap).
Qed.
End Prologue.
End TrackCache.
End QcW7.
Module QcW8.
Import Qxx Qtk Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsC Qwd Qfk QdU Qat QT Qd5 Qan QaF FrameIterationWork QbU QbR QfE QbI Qah QSl QQ QbF Qac Qh3 Qji Qai QJ QgS Qab QeG QmM QcW5 QcW7 Qgw Qgz QfL QqM QvL QaQ QN Qdm QG QdY Qae QlX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiVk input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybg(YaX(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yl y=Yl u ->YZ y bs tx msg fence first owns ->receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->Yip bs pl rows n bo arr tx log buf msg fence first x ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->Y7 a ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->YcD bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop&_&_&_&Ptr&Al&Max&_) (_&_&Before&After&AW&Core&_&Journal&_)Store Chain N Inv Buf Arena K Target Fields Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM&Links&W1&W2).
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(YwU input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct Chain as(E&Cur&Spill).
assert(Ca:YaI a ev rec tail)by exact(conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;destruct Op as[->| ->];[now left|right;now left]).
refine(YiRt cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YiVh cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed(Yed x a ev eq_refl Buf)Arena RM Lay Links W1 W2 Target Journal Fields _).
- intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yn(Yl t)stop);rewrite<-(Fin v R),<-End;exact Ptr.
- intros en mid Reach Cut Body Index Name Keys Opening _ Old.
destruct(evaluate_invariants _ _ _ _ Body)as(Dt&_&Bt&_).
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
refine(YiVj cacheTag en bs pl rows n bo arr tx log buf kb ws X msg fence first a input ctxt s0 k lower en mid rec D U P Site Reach Before After(proj1 Work)Work Old eq_refl eq_refl eq_refl _(N.le_trans _ _ _ Base(proj1 Lay))Index Name Keys Opening Dt Bt).
rewrite Body;exact Cut.
Qed.
End TrackCache.
End QcW8.
Module Qrc.
Import Qxx Qtk QjO.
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
Import Qeb Qk8 BBCopy BBPc Qe5 Qat Qdw Qaw Qd5 Qan QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QbI Qah Qcs Qbr QaR QQ QaI QbF Qb8 Qac Qai Qcj QaA Qb9 QpS QJ Qab Qaj QcUE QiH QhE Qd7 QcUY QcUa Qpg QlL QcUd Qgw Qgz QcUe QcUj QqO QcVB QcVC Qjp QcVE QcS5 QY QaL QaQ QN QG Qap Qay Qcu.
Import QcVU Q6n Qov Qrp QsC Qji QlX Qh3 Qhr Qqe Qk0 QdU QjP QqM QcVW Qqv QcR2 QfL QcSB Qj1 QcVp QcOU QcW1 QcW8 Qht QdY.
Import Qkf QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YrW start bs pl rows n bo arr tx log buf msg fence first.
Definition YiVl(Live:state 64 F->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yl y<>Yl x ->YbE(dec_clock x)y j ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y.
Definition YiVm(Live:state 64 F->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x -> (YbE(dec_clock x)y j ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y) /\ (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u -> ~Ye5 a op ->reached driver head Yz a ->List.In(w2n op)YfP ->Yip bs pl rows n bo arr tx log buf msg fence first y/\ Yqr x y).
End Prefix.
Theorem YiVn input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yjv head msg owns -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->Y1s start(lower+1) ->forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower+1<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->Live y ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc -> ~Ye5 a op ->List.In(w2n op)YfP ->List.In(w2n op)YoZ ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y/\ YiUL a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start At U P Query Tables LaunchReady x y j Past On Run Next Low W Lx Ly Old Head pc u op a NC Pc Site Fetch Call EndClock No Writer Byte.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(End:Yl y=Yl u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower+1<=clock u)by(rewrite EndClock in Low;exact Low).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yma start x Yb7(lower+1)M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live At(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query)))as(Selected&Cr&WarmHead&Launches&Quiet&Paid&Create).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&_).
refine(YiUM input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first(fun z=>Live z/\YhO start head bs pl rows n bo arr tx log buf msg fence first Live z) (fun z=>You bs tx msg fence first z/\Ypo head bs msg z)D Launches Quiet Paid Create x y j Past On Run Next ltac:(lia) (conj Lx Head) (conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head))))) (proj1(proj1 Head))W Old pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena ltac:(lia)_).
intros root stack ev rec tail l ws kb C N X Buf Res _ Fields Key stamp Bundle.
destruct(classic(w2n op=244 \/w2n op=250))as[IsQuiet|OtherLaunch].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
exact(proj1(YiV4 stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call ltac:(lia)IsQuiet End(proj1(Tables y Ly)) (proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl) (proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key Bundle)). }
destruct(classic(w2n op=241 \/w2n op=242))as[IsPaid|OtherPaid].
{ pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Selected head x y j At Past On Run Next ltac:(lia) (proj1(proj1 Head))W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch IsPaid ev rec(proj1 X)Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YuT head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuU head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YiVk stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call ltac:(lia)IsPaid End(proj1(Tables y Ly)) (proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl) (proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(YfD bs tx msg fence first x a ev eq_refl Target)_ Bundle)).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yed x a ev eq_refl Buf)Arena h pre AtH En Prefix Time))). }
assert(CreateByte:w2n op=240 \/w2n op=245)by(clear -Byte OtherLaunch OtherPaid;cbn[YoZ List.In]in Byte;intuition congruence).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YiD5 input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next ltac:(lia) (proj1(proj1 Head))W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch CreateByte Arena ev rec(proj1 X)Fr Gap(Yed x a ev eq_refl Buf))as Ready.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YuT head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuU head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YiVX stamp input ctxt s0 k(lower+1)x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call ltac:(lia)CreateByte(proj1(Tables x Lx)) (proj2(proj2(proj2 Head))Past Lx a eq_refl) (proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(YfD bs tx msg fence first x a ev eq_refl Target)Res _ Bundle)).
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq))).
Qed.
Theorem YiVo input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->lower<=high ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yb7 x ->YbC x log) -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->high+1+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yrk start(lower+1) ->Y1s start(lower+1) ->YiLH head(lower+1)bs tx msg fence first Live ->YiVl start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiVm start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Hist On ltac:(lia))as Head.
split;[exact(Rule x y j Past On Run Next Low W Lx Hist Ly Old Head Diff)|].
intros pc u op a NC Pc Site Fetch Call End No Here Writer.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
destruct(Yg4P _ head(dec_clock x)y Code Inside Run)as[Fin|(q&result&Q&LocalSite&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')Code Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as<-.
assert(TimeU:high+1<=clock u)by(rewrite EndClock in Low;exact Low).
destruct(Pass x Past On ltac:(lia)Lx Hist a u op eq_refl Here Fetch No Writer Call ltac:(lia))as(Move&Copy).
destruct(classic(List.In(w2n op)YnS))as[IsLog|NotLog].
{ pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yma start x Yb7(lower+1)M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&_&After&_).
destruct(YiSn input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D M Site IsLog Fetch eq_refl End ltac:(lia) (proj1(proj1 Head))Old Arena(Copy(or_intror IsLog))After Call Move)as(Ch&LogMotion).
exact(conj Ch LogMotion). }
destruct(classic(w2n op=85 \/w2n op=255))as[Write|OtherWrite].
{ pose proof(proj1(proj1 Head))as Bank.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_).
pose proof Old as(Full&Stack&Owned&Order&Store).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
assert(Entry:Yl a=Yl x)by reflexivity.
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Yho start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yi3 x a bs tx msg fence first _(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Chain))as Storage.
assert(Buffer:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Entry).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&Warm&Core&Links&J&_).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[I _];contradiction).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct Write as[IsStore|Destruct].
2:{ pose proof(proj1(proj2(proj2 Light)))as DestructSite.
pose proof(DestructSite head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch Destruct ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Destruct in Fetch.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(Yo5 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_&Child&_).
pose proof Runtime as(hp&_&_&_&Ptr&_).
assert(Ca:YaI a ev rec tail)by exact(conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill))).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain(proj2(proj1 Head))Saved).
- exact(YuT head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuU head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Chain Missing)). }
pose proof(proj2(Yho start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(YiUJ input ctxt s0 k a u ev rec(lower+1)bs pl rows n bo arr tx log buf msg fence first root stack tail l hp D U P Site Fetch Call ltac:(lia)Layout Child(YfD bs tx msg fence first x a ev Entry Target)J Cells Before After Ca Nest Xa Ptr Buffer Res(Ys3 x a bs tx msg fence first ev Entry Log) (YEW x a Entry Order)(Yzm x a msg Entry Stack) (YBY x a bs tx msg fence first Entry Owned)Move Storage)as((Xu&_&Obs) &Post&Motion).
exact(conj(YiMs start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(YiQ0 x a u y Entry End Motion)). }
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(Writes head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch IsStore ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsStore in Fetch.
destruct(YiTj input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Core Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage)as(Xu&Obs&Keep).
destruct(YiTi input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage(YiSu a u root stack ev rec tail l Nest Xa Obs Keep))as(Post&Motion).
exact(conj(YiMs start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(YiQ0 x a u y Entry End Motion)). }
destruct(classic(YiT1(w2n op)))as[Byte|OtherByte].
2:{ assert(NotStationary:~YiLI(w2n op)).
{ unfold YiT1,YiLf in OtherByte;unfold YiLI;cbn[List.In];intuition congruence. }
pose proof(YiLM _ Writer NotStationary NotLog(fun H=>OtherWrite(or_intror H)))as Byte.
destruct(YiVn input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns Live D At U P Query Tables LaunchReady x y j Past On Run Next ltac:(lia)W Lx Ly Old Head pc u op NC Pc Site Fetch Call EndClock No Writer Byte)as(Post&Motion&_);exact(conj Post Motion). }
pose proof(YiT5 input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first floor owns Live D U P Bound Geo Front Query Journal Tables)as Step.
refine(YiSv start head x y a u(lower+1)bs pl rows n bo arr tx log buf msg fence first(YiT3 start head bs pl rows n bo arr tx log buf msg fence first Live)YiT1 op Step Past On ltac:(lia)_ eq_refl End ltac:(lia)Site Fetch Call ltac:(lia)Move Copy Byte(proj1(proj1 Head))Old _).
- exact(conj(conj Lx(conj Head(proj2(proj2(proj2(proj2 Old))))))(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head)))))).
- intros root stack ev rec tail l Nest Chain X Buffer Res Storage Back.
destruct(classic(w2n op=71))as[Self|NotSelf].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Self in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&_&_&Links&_).
exact(YiSs input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Runtime Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
destruct(classic(w2n op=93))as[Is|Not].
2:{ destruct Byte as[[B93|B71]|[Acc|Load84]].
- contradiction.
- contradiction.
- destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&_&After&Warm&Core&_&J&_).
unfold w2w in Fetch.
exact(YiSI input ctxt s0 k(lower+1) (w2n op)a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l D U P Site Acc(fun E=>Copy(or_introl E))Buffer Front Warm Core J After ltac:(lia)Fetch Call Move Nest X Res Storage Back).
- change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Load84 in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&After&Warm&_&Links&J&_).
exact(YiSk input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Warm Buffer J(proj1(proj2 Old)) (proj1(proj2(proj2 Old)))Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Is in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&_&_&Links&J&Cap).
refine(YiTo input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l D M Site After Links Fetch Call Move Nest X Res Storage Back _).
intros z(regions0&basecache&lencache&Rtcache&Ocache&Highcache&Apartcache&Cellcache).
destruct(YaM _ _ _ Nest)as((Frcache&Gapcache&_) &_).
refine(transient_packet_observe input ctxt s0 k a u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z D Site Fetch Call(proj1 X)Frcache Gapcache Runtime Before After J Cap _).
exists regions0,basecache,lencache;exact(conj Rtcache(conj Ocache(conj(or_intror(conj Highcache Apartcache))Cellcache))).
Qed.
Theorem YiVp input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->lower<=high ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yb7 x ->YbC x log) -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->high+1+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yrk start(lower+1) ->Y1s start(lower+1) ->YiLH head(lower+1)bs tx msg fence first Live ->YiVl start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiRk start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(YiVo input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns Live D At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(End&Other).
split;[exact(fun C=>proj1(End C))|]. intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
exact(proj1(Other pc u op NC Pc Site Fetch Call EndFrame No Here Writer)).
Qed.
End Qrc.
Module QcW9.
Import Qjx QcP9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnD Qeu Qve QbRv QcM Qgi Qhv Qnn Qaa Qcn FrameIterationWork Qa5 Qao QfI QbR QaG Qbr QaR QaI QbF QCZ Qai Qcp QJ Qgw QwJ QfL QN QG Qa3 QiA Qru.
Import QlU Qkf Qau QcTR QcC Qfk.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YiVq(s t:T)child top ev rec tail bs pl rows n bo arr tx log buf msg fence first:=exists ws kb Y,Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y/\ (forall b len,Yoa s((child,top)::(ev,rec)::tail)b len ->Y b len) /\ (forall b len,YcK t ev b len ->Y b len).
Lemma YiVr(start s t:T)child top ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first:YaI s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->Yvh start s ->Ya6 t ev rec ->Yd9 s t ev rec ->YiVq s t child top ev rec tail bs pl rows n bo arr tx log buf msg fence first ->Yip bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros Current Nested Head(Et&Ct&_)Obs(ws&kb&Y&Bundle&Old&Parent).
destruct(proj2 Head _ _ _ Current)as((_&_& (_&All&_) &_) &_).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest&Eq);injection Eq as<- <- <-;exact Rest. }
assert(Full:Yzu s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _ C(proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Only:forall e q rest,YaI t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YE in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcK t p b len ->YcK s p b len).
{ intros p r I;destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y3U s t ev p r High Fr Above(Full p r I)). }
intros e q rest Next.
destruct(Only _ _ _ Next)as(-> & -> & ->).
apply(YiOc t bs pl rows n bo arr tx log buf msg fence first _ ws kb Y(proj1(Y8U bs pl rows n bo arr tx log buf msg fence first ws kb Y cacheTag t Bundle))).
intros p r[Pair|I]b len Item.
- injection Pair as<- <-;exact(Parent b len Item).
- apply Old;exists p,r;split;[right;now right|exact(Back p r I b len Item)].
Qed.
End TrackCache.
Import Parameters SourceSemantics.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiVs input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first(x y:T)j(Extra:Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->YbX start x ->YbE(dec_clock x)y j ->Yvh start x -> (forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya6 y parent prev ->Yd9 x y parent prev ->Extra/\ exists cacheTag ws0,Yaz x ws0(fst cacheTag) /\ YiVq cacheTag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first) ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y/\ Extra.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEb input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd9 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaI x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaM _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya6 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(More&tag&w&AtX&Post).
split;[exact(YiVr tag start x y child rec parent prev rest _ _ bs pl rows n bo arr tx log buf msg fence first C N Full St Obs Post)|].
split;[|exact More].
destruct Post as(ws1&kb&Y&Bundle&_).
pose proof(proj2(Y8U bs pl rows n bo arr tx log buf msg fence first ws1 kb Y tag y Bundle))as AtY.
intros hp ws item next Top0 Initial0 Final0.
destruct(live_cache_unique x w(fst tag)ws item AtX Initial0)as(_&Eq).
destruct(live_cache_unique y ws1(fst tag)ws next AtY Final0)as(_&Eq2).
subst item next;intros base len Min Size Bound Clear;exact Clear.
Qed.
End QcW9.
Module QcWA.
Import QZ Qaa.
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
Import QiV Qb1 QHU QT QU Qxm Qao QQ Quz QbDq QaA QnA QaQ QN Qar Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import ListNotations.
Import Qi5 Qaa Qda QcTb Qey Qaz5 QaT.
Lemma YiVt {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:YHg s bs tx msg fence first hp old fresh warm owns ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(_&_&_&BT&TF&FM&MF&FH&_&_&Bl&_&_&Group&_)D B Keep.
refine(Y5w s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Keep;left;unfold YA.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r(old++fresh))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|].
intros b len a Seg Cell;apply Keep;do 3 right;exists r,b,len;auto.
Qed.
Lemma YiVu {F}(s t:state 64 F)child bs tx msg fence first bound account storage(owns:word 64->N->Prop):mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->evaluate(Yir,s)=(None,t) ->account_snapshot s t bs tx.
Proof.
intros M Ch Fr Access Links Rt Bs Tx Msg Call.
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfQJ en last bs tx msg fence first owns child bound account storage ret k M Name Fr(YiU s en bound child account storage eq_refl Access)Links(Yjg s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))Bs Tx Msg Body Debit)as(_&_&_&_&hp&o&f&Layout&Cold).
refine(Ycg s en(set_locals(locals s)last)bs tx(Yd3 s s en bs tx eq_refl(Yji s bs tx))_).
exact(YiVt en(set_locals(locals s)last)bs tx msg fence first hp o f[account;storage]owns Layout D Byte Cold).
Qed.
End QcWA.
Module QcWB.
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
Import Qey Qo5 QSs QaQ QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
  Definition YiVv(owns:word 64->N->Prop) (h top b:word 64)len:=owns b len \/ (w2n h<=w2n b/\24<=len/\w2n b+len<=w2n top).
Lemma YiVw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:w2n h<=w2n top ->YgV s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->YgV t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first(YiVv owns h top).
Proof.
intros Grow(H&_&_&_&_&_&_&Room&_&_&O&R&W&Group&_) (Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_) (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yn in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Ywf s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Ywf s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Ywf s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len[I|(Low&Size&End)].
- specialize(Bounds' b len I);lia.
- split;[lia|auto]. }
split;[|exact(proj2 Gt)];intros item I;split;[exact(proj1(proj1 Gt item I))|].
intros b len c k[Old|(Floor&_)]Seg.
- exact(proj2(proj1 Group' item I)b len c k Old Seg).
- right;pose proof(proj2(proj2(YJa s h item c k(proj1(proj1 Group item I))Seg)));lia.
Qed.
End QcWB.
Module QcWC.
Import QaC QcWA Qda.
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
Import Qyx Qbxa QbbX Q95 QbbW Qat QZ Qa2 QU Ql8 QDz QvH Qnn Qao QfI Qql QaE Qm4 Qey QQ QXV Qov QcWB Qo5 QfL QeK Qbi QN Qar QbAE Qae QlU Qkf Qau QcC.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi evaluate.
Import ListNotations.
Theorem YiVx {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yer s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence ->w2n log+YP<=w2n tx -> (forall b len,YcK s parent b len ->X b len) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->evaluate(Ydl,s)=(None,t) ->account_snapshot s t bs tx/\exists hp top,Yn s hp/\Yn t top/\ Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb(YiVv X hp top).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Parent(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Saved&Pin)E.
assert(ItemAway:Yau(YcK s parent)item).
{ intros b len c k A Seg;exact(High b len(Parent b len A)c k Seg). }
assert(RowAway:forall q,List.In q L ->Yau(YcK s parent)q).
{ intros q I b len c k A Seg;exact(Saved q I b len c k(or_introl(Parent b len A))Seg). }
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgVe s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf66 s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbP k _(YbL k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yau(YcK s parent)r ->forall b len a,YV r b len ->YA b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YA in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
pose proof(YrP s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK)as Post.
split.
{ refine(YiVt s t bs tx msg fence first hp old fresh warm(YS bs pl rows n bo arr tx log builder fence first)Lay Dom Byte _).
intros a Case;apply LK;destruct Case as[C|[C|[C|(q&b&len&I&Seg&Cell)]]].
- now left.
- right;now left.
- right;right;now left.
- do 3 right;exists q,b,len;split;[apply in_or_app;auto|auto]. }
exists hp,top;refine(conj H(conj Pt(conj _ _))).
{ exact(YiVw s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm X(proj1 Span)Lay Post RT). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj _(conj _ _))))).
3:{ intros b len[I|(Low&_)]c k Seg;[exact(High b len I c k Seg)|].
destruct Cache as(h&H0&_&_&Base&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
right;exact(N.le_trans _ _ _(proj2(proj2(YlB s hp ws item Base C0 c k(or_intror Seg))))Low). }
4:{ split;[|exact Pin]. intros q I b len c k[[Old|(Low&_)]|Region]Seg.
- exact(Saved q I b len c k(or_introl Old)Seg).
- pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first L q Ext I hp old fresh warm Lay))as R.
right;exact(N.le_trans _ _ _(proj2(proj2(YJa s hp q c k R Seg)))Low).
- exact(Saved q I b len c k(or_intror Region)Seg). }
{ apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia. }
2:{ refine(YgVf s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
+apply Early;unfold YA in B;lia.
+apply Early;unfold YA in T;lia.
+apply LK;right;right;now left.
+apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcF s hp _ _ _ _ Rep Base Wide b len S)))).
+apply Early;unfold YA in J;lia. }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(YiR s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YA in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(YlB s hp ws item Low C0 b len(or_intror Seg))))).
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact Post.
Qed.
Theorem YiVy(s t:state 64 HostMemory.HostMemory)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yer s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence ->w2n log+YP<=w2n tx ->Yi1C s parent -> (forall b len,YcK s parent b len ->X b len) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->evaluate(Ydl,s)=(None,t) ->account_snapshot s t bs tx/\exists Y,Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y/\ (forall b len,X b len ->Y b len) /\ (forall b len,YcK t parent b len ->Y b len).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Big Parent Start Run.
destruct(YiVx s t child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X M Fr Above Ch Ix Chain Pk Logs Floor After Parent Start Run)as(Snap&hp&top&Ptr&Stop&Next).
split;[exact Snap|].
exists(YiVv X hp top);split;[exact Next|split;[intros;now left|]].
pose proof(proj1 Start)as(h&_&_&_&H&Al&Max&_).
pose proof(Yde s hp h Ptr H)as Eq;subst h.
destruct(YhGk s t parent previous hp child M Fr Above(proj1(proj1 Ix))Ch Ptr Max Al Pk Run)as(Extent&Del&l&Pre&Post&Vec).
intros b len[I|(v&cap&Slot&Data&Size&Small&Low& ->)].
- destruct(Del b len I)as[Old|New].
+left;apply Parent;now left.
+right;exact(conj New(Extent top Stop b len I)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec top Stop b cap Data Size Small)as[(D&C)|(AboveHp&End&_& [Min|One])].
+left;apply Parent;right;exists l,cap;auto 8.
+right;split;[exact AboveHp|split;[lia|exact End]].
+destruct Pk as(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_).
rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One).
Qed.
End TrackCache.
End QcWC.
Module QcWD.
Import Qda.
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
Import QJN Qat QU Ql8 Qnn Qao QfI QbR Qql QaE QUA QQ Qov QcW9 QcWC QcQ5 QJx QwJ QeK QN QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiVz(s u z:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb:let builder:=BuilderKeyBuffer buf in let X:=Yoa s((child,top)::(parent,prev)::rest)in YaI s child top((parent,prev)::rest) ->Ys2 s msg ->YuH s ->YH parent ->w2n child+280<=w2n parent ->YcC u parent prev ->mapped u ->Ya u(strlit "child")child ->Yer u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydl,u)=(None,z) ->YiHO s u parent ->w2n log+YP<=w2n tx ->Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->account_snapshot u z bs tx/\YiVq cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Full M Ch I Run Prefix After Seed.
pose proof(proj1 Seed)as Ru.
destruct(YiHR s u parent Prefix)as(Back&Headers).
assert(Big:Yi1C u parent).
{ intros l data Slot Data One.
destruct(Headers l data 1 Slot Data One)as(Old&Base&Cap).
exact(proj1(proj1(proj2(Order child top _ C)))l data Old Base Cap). }
assert(Both:forall b len,YcK u parent b len ->X b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
assert(Chain:Ycx u bs tx msg fence first[(parent,prev)]).
{ exists X;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)). }
assert(LogSpace:Ykp u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Low.
assert(A:YcK u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists X;auto]. }
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(YfyX u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)as(Logs&Base).
destruct(YiVy cacheTag u z child parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X M Fr Gap Ch I Chain Full Logs Base After Big(fun b len A=>proj1(Both b len A))Seed Run)as(Snap&Post).
split;[exact Snap|exists ws,kb;exact Post].
Qed.
Lemma YiW0(s z t:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:YiVq cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiHO z t parent -> (forall ws kb Y,Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb Y ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y) ->YiVq cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(ws&kb&Y&Bundle&Old&New)Headers Pass.
exists ws,kb,Y;split;[now apply Pass|split;[exact Old|]].
intros b len A;exact(New b len(proj1(YiHR z t parent Headers)b len A)).
Qed.
End TrackCache.
End QcWD.
Module QcWE.
Import Qda Qtk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZY Qyx QbNG Qat QUt QgB Qag Qao QfI QaE QQ Qcp Qab QmM QcQC QcWD QcW9 QcQD QcQ5 QfL Qps QnA QN Qds QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition storage_keys:=Yy1++[strlit "ws";strlit "journal_n";strlit "journal";strlit "journal_cap"].
Lemma YiW1(s t:S)stmt r bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(stmt,s)=(r,t) -> (forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Run Keys Low(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Tables:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;apply Keys;apply in_or_app;left;cbn in I|-*;tauto).
split.
{ refine(Yjg s t _ _ _ _ _ _ RT D B _ Low).
intros k I;apply Keys;apply in_or_app;now left. }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhn s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply Low;lia.
- refine(YyK ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s t Tables _ D B Low Prefix).
apply Keys;apply in_or_app;right;now left.
- refine(Yfut bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yrz tx cacheTag)L Before After s t stmt r Rows Run Tables _ Low).
intros k I;apply Keys;apply in_or_app;right;now right.
Qed.
Lemma YiW2(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 y ev rec -> (Yl y=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YiHo z y ev rec M Fr Lo Room St Exit)as(_&_&Kept&_).
destruct Exit as[Eq|(h&u&H&Run&Y)].
- exact(pinned_frame cacheTag z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Eq Seed).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
apply(pinned_frame cacheTag u y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Y).
refine(YiW1 h u YxA None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Run _ _(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)).
+intros k I;set(allow:=fun f=>bool_decide(f=strlit "frame_exception") ||bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(YxA,h)(proj1 Mh)_ _ _ Run);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];vm_compute;reflexivity.
+intros a End;rewrite<-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.
Lemma YiW3(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 y ev rec -> (Yl y=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Qda.account_snapshot z y bs tx.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YiHo z y ev rec M Fr Lo Room St Exit)as(_&_&Kept&_).
destruct Exit as[Eq|(h&u&H&Run&Y)].
- exact(Yd3 z z y bs tx Eq(Yji z bs tx)).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yd3 z u y bs tx Y(Ycg z h u bs tx(Yd3 z z h bs tx H(Yji z bs tx)) (Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X h u(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)D Byte _))).
intros a End;rewrite<-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.
Lemma YiW4(x z y:S)child top ev rec rest bs pl rows n bo arr tx log buf msg fence first:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 y ev rec -> (Yl y=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->YcC z ev rec ->YiVq cacheTag x z child top ev rec rest bs pl rows n bo arr tx log buf msg fence first ->YiVq cacheTag x y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros B L M Fr Lo Room St Exit Full Resume.
refine(YiW0 cacheTag x z y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first Resume _ _).
- destruct Resume as(ws&kb&Y& (Rt&_) &_).
destruct Rt as(hp&_&_&_&Ptr&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
pose proof(YiHp z y ev rec Fr Lo Room(YiHo z y ev rec M Fr Lo Room St Exit))as(_&_&Keep&_).
apply(YiHP z y ev rec Full).
intros a A;apply Keep.
destruct(Yzx z ev rec hp a(Yfg z ev rec Full)Fr Ptr A)as[H|H];[left;lia|now right].
- intros ws kb Y;exact(YiW2 z y ev rec _ _ _ _ _ _ _ _ _ _ _ _ ws kb Y B L M Fr Lo Room St Exit).
Qed.
End TrackCache.
End QcWE.
Module QcWF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qar Qae QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaL.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaE QwT Qb4m Qy9 QbA Qb8h Qb99 Qaz5 Qlr Qbh Qbk Qa7 Qbi QaC.
  Theorem YiW5 {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:Yr8 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YJK x y log ->w2n bs+80<dimword 64/\ exists hp old,List.Forall2(YaU x bs)(block_rows++[YaJ])old/\ Ycd(fun b len=>b=bs/\len=80)x y/\ forall q,List.In q old ->Ybj x hp q/\Ycd(YV q)x y.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Pass.
pose proof Lay as(H&Al&Lim&BsTx&_&_&_&_&_&_&Bl&Bind&_&_&ND&Bounds).
destruct(Ext hp old fresh warm Lay)as(Group&Diff).
set(allrows:=inners++fresh).
destruct(Yf1e(fun _=>True)allrows)as(items&Unique&Sub&Cover).
assert(Journal:forall i tab,w2n i<w2n count ->Yj x(YhA log i)0=Word tab ->List.In tab(map Yq items)).
{ intros i tab Lt T;apply Cover;[exact I|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->exists r,Yq r=tab/\List.In r allrows).
{ intros off Io S;destruct(YYl off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybo x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
assert(Inside:forall r,List.In r items ->List.In r(inners++(old++fresh)++warm)).
{ intros r Ir;destruct(Sub r Ir)as(J&_);apply in_app_or in J as[J|J];apply in_or_app;[now left|right].
apply in_or_app;left;apply in_or_app;now right. }
assert(Protect:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall r,List.In r items ->forall c k,YV r c k ->YU b len c k) ->forall a,YA b len a ->memory y a=memory x a).
{ intros b len Low Size End Away.
assert(Fit:forall h,Yn x h ->w2n b+len<=w2n h).
{ intros h P;unfold Yn in H,P;rewrite H in P;now injection P as<-. }
refine(proj2(Pass b len(fun _=>False)Low Size Fit _)).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj Unique(conj Journal _))))))).
- split.
+intros r Ir;destruct(proj1 Group r(Inside r Ir))as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*exact(Away r Ir c k Seg).
*apply(Apart log YP c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(Inside r Ir)(Inside q Iq)).
- intros t Bad;contradiction. }
assert(Bs:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;split;reflexivity).
split;[pose proof(w2n_lt tx);lia|].
exists hp,old;split;[exact Bl|split].
- intros b len a(-> & ->)C;destruct(Bounds bs 80 Bs)as(L&K&E).
exact(Protect bs 80 L K E(fun r Ir c k S=>proj2(proj1 Group r(Inside r Ir))bs 80 c k Bs S)a C).
- intros q Iq.
assert(J:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(Q:List.In q(inners++(old++fresh)++warm))by(apply in_or_app;now right).
pose proof(proj1(proj1 Group q Q))as Ready;split;[exact Ready|].
intros b len a Seg C;destruct Ready as(L&_&Wide&Live).
destruct(YcF x hp _ _ _ _ Live L Wide b len Seg)as(B&K&E).
refine(Protect b len B K E _ a C).
intros r Ir c k S;refine(proj2 Group r q(Inside r Ir)Q _ b len c k Seg S).
destruct(Sub r Ir)as(Ir0&_);apply in_app_or in Ir0 as[I0|I0];[exact(Diff r q I0 J)|].
rewrite<-List.app_assoc in ND;intros Eq.
apply(YeWN old _ q r ND Iq(in_or_app _ _ _(or_introl I0)));now symmetry.
Qed.
Import QcTb Qda Qgz Ql3 Qn6 Qab Qaa Qat.
Lemma YiW6 {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:YfX bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(epilogue_call,x)=(None,ep) ->YJK x ep log ->evaluate(YoN,ep)=(None,fin) ->Yl t=Yl fin ->account_snapshot x t bs tx.
Proof.
intros(_&_&_&address&lo&prior&_&R&_)Epi Pass Root End.
destruct(YiW5 x ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior R Pass)as(Fit&hp&old&Rows&Block&Keep).
destruct(evaluate_invariants _ _ _ _ Epi)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Root)as(D1&_&B1&_).
refine(Yd3 x fin t bs tx End _).
refine(Y5w x fin bs tx hp old(eq_trans D1 D)(eq_trans B1 B)Rows _ _).
- intros i Bound;unfold Yj;rewrite(YNJ ep fin Root).
apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YA;rewrite Yo by lia;lia.
- intros q I;destruct(Keep q I)as(Q&Same);split;[exact Q|].
intros b len a Seg C;rewrite(YNJ ep fin Root);exact(Same b len a Seg C).
Qed.
End QcWF.
Module QcWG.
Import Qaa QcWF QcTb Qda.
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
Import alignment.
Import QaC QfR Qmq Qyx QbbP Qat QZ QdQ Qag Qdw QUM Qy9 Qb4i Qxr QaE Qm4 QQ Qab Qcv QmM Qb9A QfL QjZ QaL QN Qar QnX QaT Qae Qcu QlU Qkf Qau QcC.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi.
Lemma YiW7 {F}(x y:state 64 F):mapped x ->witer journal_guard journal_body x y ->be y=be x/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws").
Proof.
intros M Run;enough(mapped y/\be y=be x/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))by tauto.
induction Run as[|w wv r u Wi(Mw&Byte&Name)Guard Nz Tick B Rr];[auto|].
split;[exact(YI _ _ _ _ B Mw)|split].
- destruct(evaluate_invariants _ _ _ _ B)as(_&_&E&_);exact(eq_trans E Byte).
- refine(eq_trans _ Name).
exact(Yap _ _(proj1 decoder_keeps_ws) (journal_body,dec_clock w)(proj1 Mw)ltac:(vm_compute;reflexivity)_ _ B).
Qed.
Theorem YiW8 {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->witer journal_guard journal_body x y ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run(Rx0&item&address&L& (Placed&C) &Gaps&Loc&High& (prior& (rn&State) &Floor) &Saved&Pin).
pose(builder:=BuilderKeyBuffer buf).
pose(lo:=Yrz tx cacheTag).
pose proof Bounds as(Before&Aft&Bo&Arr&_).
assert(After:w2n log+YP<=w2n tx)by lia.
pose proof State as(N&Cap&Dir&Hist&Rm&O&Ext0&Cv0).
pose proof Rm as(h0&os0&fs0&ws0&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds0).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id0& (_& (_&SlotO) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id0;exact SlotO. }
destruct(YME x y bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))Run)as(_&_& (_&_&Dom&Mono) &Preserve&Pass).
pose(owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YFS x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:Yr8 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)by(exists rn,L;exact State).
split.
2:{ destruct(YiW5 x y bs pl rows n bo arr tx log address builder msg fence first prior Rx Pass)as(Fit&heap&tabrows&Bl&Block&Keep).
refine(Y5w x y bs tx heap tabrows Dom(proj1(YiW7 x y M Run))Bl _ Keep).
intros i Bound;unfold Yj;apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YA;rewrite Yo by lia;lia. }
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Bounds0 _ _ Reg))as Low.
pose proof(Yer5 x y tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Reg Before After Rm O Ext0 Cv0 Run)as Ry.
destruct(YgVQ y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/Yop ws item b len -> (forall a,YA b len a ->memory y a=memory x a) /\ (forall top r,Yn y top ->Ybj y top r ->Ygm prior(Yq r) ->forall c k,YV r c k ->YU b len c k)).
{ intros b len Choice.
refine(YgVS x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct Choice as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Ya8 x h top q r Q Ready A);subst q.
destruct Choice as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+exact(Saved r I b len c k(or_intror(or_intror S))Seg). }
assert(New:Yaz y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(YiW7 x y M Run)as(Byte&Name).
refine(YiR x y hp stop ws item Cache Grow _ Dom Byte _).
+exact Name.
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split;[exact(Preserve X Rx0)|].
exists item,address,L';refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Rows _))))).
- apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YA,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YP5 y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- split;[|exact Pin]. intros r I b len c k Region Seg.
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
destruct Region as[Old|S].
+refine(proj2(YgVS x y bs pl rows n bo arr tx log address builder msg fence first prior X b len Rx Rx0 Old Pass _)top r(proj1 Layout)Ready(Only r I)c k Seg).
intros h1 q Ptr Rq Registered d size Cell.
destruct(Cv _ Registered)as(other&J&Eq).
pose proof(proj1(Each other(in_or_app _ _ _(or_introl J))))as Qo.
assert(other=q)by exact(Ya8 x h h1 other q Qo Rq Eq);subst other.
exact(Saved q J b len d size(or_introl Old)Cell).
+exact(proj2(Replay b len(or_intror S))top r(proj1 Layout)Ready(Only r I)c k Seg).
Qed.
Theorem YiW9(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yaw x ->YbV bs tx log bo arr floor -> (exists e w,Yl e=Yl x/\witer journal_guard journal_body e w/\Yl y=Yl w) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot x y bs tx.
Proof.
intros M Links Bounds(e&w&Fe&W&Fw)Seed.
pose proof Bounds as(B&L&A&T&_).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YiW8 e w bs pl rows n bo arr tx log buf msg fence first floor ws kb X Me(Ycb x e Fe Links)Bounds W(pinned_frame cacheTag x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fe Seed))as(Pin&Snap).
exact(conj(pinned_frame cacheTag w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fw Pin) (Yd3 x w y bs tx Fw(Ycg x e w bs tx(Yd3 x x e bs tx Fe(Yji x bs tx))Snap))).
Qed.
Theorem YiWA(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yaw x ->YbV bs tx log bo arr floor -> (exists e w,Yl e=Yl x/\witer journal_guard journal_body e w/\Yl y=Yl w) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Route Seed.
exact(proj1(YiW9 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Route Seed)).
Qed.
Theorem YiWB(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,y) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run Seed.
pose proof Bounds as(B&L&A&T&_).
assert(After:w2n log+YP<=w2n tx)by lia.
destruct(YeXo x y(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- split;[|exact(Yd3 x x y bs tx Fr(Yji x bs tx))]. exact(pinned_frame cacheTag x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fr Seed).
- exact(YiW9 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds(ex_intro _ e(ex_intro _ w(conj Fe(conj W Fw))))Seed).
Qed.
Theorem YiWC(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,y) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Run Seed.
exact(proj1(YiWB x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Seed)).
Qed.
End TrackCache.
End QcWG.
Module QcWH.
Import Qjx Qda QfL.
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
Import QfR Qeu QbxQ QcM QgB QhA QdQ Qdw QZy Qgi Qcw Qgc QcX Qh7 Qcn FrameIterationWork Qa5 Qao QfI QbR QaG Qah Qcs QaE QaX Qbr QaR QQ QaI QbF Qb8 Qac Qai Qcp QJ Qb0 Qab QmM QiH QhE QcWE QcWG QcW9 Qqt Qrc Qgw QwJ QfL QY QN QG Qa3 Qru Qcu.
Import QlU Qkf Qau QcTR.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiWD(start x y:T)bs pl rows n bo arr tx log buf msg fence first:=forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Ya6 y parent prev ->Yd9 x y parent prev ->forall mid ep en result z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached YR(dec_clock x)Qcw.finish_body en ->Yl en=Yl ep ->mapped en ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->forall ws kb,Ya5 start ws ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa x((child,rec)::(parent,prev)::rest)) ->account_snapshot en z bs tx/\YcC z parent prev/\YiVq cacheTag x z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
End TrackCache.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YiWE(x y:T)bs pl rows n bo arr tx log buf msg fence first:=account_snapshot x y bs tx/\exists ws kb X,Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X/\ forall tag,Ydh tag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists w k Y,Ydh tag y bs pl rows n bo arr tx log buf msg fence first w k Y.
Theorem YiWF input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor(x y:T)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->YbX start x ->YbE(dec_clock x)y j ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->Yaw x ->YbV bs tx log bo arr floor -> (forall cacheTag,YiWD cacheTag start x y bs pl rows n bo arr tx log buf msg fence first) ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y/\ YiWE x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Layout Release P Res HeadSite Pre On Run Next Low Bank Step Inv Links Geo Body.
refine(YiVs input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first x y j _ D Layout Release P Res HeadSite Pre On Run Next Low Bank Step(proj1 Inv)_).
intros child rec parent prev rest Chain Fr Gap St Obs.
pose proof(reached_trans _ _ _ _ _ _ HeadSite(Yck head x Pre))as Site.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Geo as(B&L&Bo&Arr&_).
assert(After:w2n log+YP<=w2n tx)by lia.
destruct(YiOe input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first D Site Chain ltac:(lia)Inv)as(ws&kb&Work&Key&OldSeed).
enough(Keep:forall tag,Ydh tag x bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa x((child,rec)::(parent,prev)::rest)) ->account_snapshot x y bs tx/\YiVq tag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ split.
- destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag0&Pin0).
split;[exact(proj1(Keep tag0 Pin0))|].
exists ws,kb,(Yoa x((child,rec)::(parent,prev)::rest));split;[exact OldSeed|].
intros tag Pin;destruct(Keep tag Pin)as(_&w&k0&Y&New&_);exists w,k0,Y;exact New.
- destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag&Pin).
exists tag,ws;exact(conj(proj2(Y8U bs pl rows n bo arr tx log buf msg fence first ws kb _ tag x Pin))(proj2(Keep tag Pin))). }
intros cacheTag Seed.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&RecX&Ch).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite RecX in R;injection R as<-.
pose proof(Ymq _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:Ymw y)by(destruct(Ye8 y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg7d(dec_clock x)y j(proj1 M)Run Act Step)as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcw.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\ (Yl y=Yl z \/exists h u,Yl h=Yl z/\evaluate(YxA,h)=(None,u) /\Yl y=Yl u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(proj1(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaM _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Mz:mapped z)by exact(YI _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya6 u parent prev)by(change(Ya6(Yl u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhGU h u parent prev Mh Fr Room Su Catch))). }
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
pose proof(pinned_frame cacheTag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(YiWB cacheTag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _ Mm(Ycb x mid Mid Links)Geo Call S1)as(S2&PreSnap).
pose proof(pinned_frame cacheTag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
destruct(Body cacheTag child rec parent prev rest Chain Fr Gap ltac:(lia)Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws kb Work Key S3)as(Snap&Packet&Resume).
split.
{ destruct Resume as(w&k0&Y&Post&_).
refine(Ycg x mid y bs tx(Yd3 x x mid bs tx Mid(Yji x bs tx))_).
refine(Ycg mid en y bs tx(Yd3 mid ep en bs tx End PreSnap)_).
exact(Ycg en z y bs tx Snap(YiW3 cacheTag z y parent prev bs pl rows n bo arr tx log buf msg fence first w k0 Y B After Mz Fr ltac:(lia)Room St Exit Post)). }
exact(YiW4 cacheTag x z y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first B After Mz Fr ltac:(lia)Room St Exit Packet Resume).
Qed.
End QcWH.
Module QcWI.
Import Qda Qtk.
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
Import QfR Qbgh Q3W Qt4 QT QU QPZ Qdw Q71 QDL QW7 QAx Qao QaG QrP QaE Qm4 QQ Qab Qb9A QcWG QcQr QjZ QN Qcu QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiWG(h u:T)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped h ->Yaw h ->YbV bs tx log bo arr floor -> (exists e w,Yl e=Yl h/\witer journal_guard journal_body e w/\Yl u=Yl w) ->Ydh cacheTag h bs pl rows n bo arr tx log buf msg fence first ws kb X ->YkO h u.
Proof.
intros M Links Bounds(e&w&E&Run&W) (_&item&address&L&_&_&_&_& (prior& (rn&State) &_) &_).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite E).
destruct(YME e w bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycb h e E Links)Bounds(YeXi h e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))Run)as(_&_&Prot&_).
exact(Yps h e u(Ynk h e E)(Yps e w u Prot(Ynk w u W))).
Qed.
Theorem YiWH(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped s ->YH child ->YE s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yaw s ->YbV bs tx log bo arr floor ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl t=Yl last ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot s t bs tx.
Proof.
intros M Fr Act Empty Links Bounds Pre Run Caught Err Handler End Seed.
pose proof Bounds as(BL&Lo&Bo&Arr&_).
assert(LT:w2n log+YP<=w2n tx)by lia.
destruct(Ygjs s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof Fee as(G&D0&Byte&_).
pose proof(Yvv cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT(conj G(conj D0(conj Byte(Ygjr _ _ _ Fr Fee))))Seed)as Sh.
destruct(YiJA s h child bs tx msg fence first X Fr Fee(proj1 Seed))as(_&_&Lh&_).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YMR _ _ _ _ Handler)as(u&Restore&Tail).
pose proof(Ygjt h u Mh Restore)as Path.
pose proof(YiWG h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as High.
destruct(YiW9 cacheTag h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as(Su&Snap).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YE u child)by(unfold YE;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymr _ Y1b eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygjq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOA u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
destruct Change as(Gl&Dom&Order&Words).
split.
2:{ exact(Ycg s h t bs tx(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s h Seed D0 Byte(Ygjr _ _ _ Fr Fee)) (Ycg h u t bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X u t Su Dom Order(Ygjr _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))). }
refine(Yvv cacheTag u t bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT _ Su).
exact(conj Gl(conj Dom(conj Order(Ygjr _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))).
Qed.
End TrackCache.
End QcWI.
Module QcWJ.
Import Qda Qtk.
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
Import lemmas.
Import Qmq Qyx Qb3 Qbzu QFt Qat QZ Qag Qye Qao QfI QaE QQ QdX Quz Qcp QcQh QcQG QcQA QcQ5 QB8 Qb5T QN Qar Qbc8 Qae QlU Qkf Qau QcC.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Definition YiWI:=Eval vm_compute in call_closure 5000[] (map strlit["set_retdata";"stack_push";"address_to_u256"]).
Local Definition YiWJ f:=existsb(fun g=>bool_decide(g=f))YiWI.
Lemma YiWK(s t:T)p r: (p=YA1 \/p=YuQ \/p=YJG) ->mapped s ->evaluate(p,s)=(r,t) ->forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(Yap k YiWJ _(p,s)(proj1 M)_ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.
Lemma YiWL(s t:T)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcC s ev rec ->be t=be s -> (forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall hp,Yn s hp ->w2n hp<=scratchStart -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUk s s t ev[] /\forall bs tx msg fence first,Ycc s t bs tx msg fence first) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcC t ev rec/\YiHO s t ev/\ Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s t bs tx.
Proof.
intros BL LT Full Byte Keys Effects Seed.
pose proof Seed as(Rt&item&address&L& (Placed&C) &Gaps&Loc&High&Rows&Saved).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
destruct(Effects hp H Lim)as(Keep& (Dom&Mono&Words&_) &Pass).
split;[exact(Yoi s t ev rec Full Dom Mono Words)|].
split;[exact(YiHP s t ev rec Full Words)|].
split;[|exact(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s t hp Seed H Dom Byte(fun a _=>Keep a))].
split;[exact(Pass bs tx msg fence first X Rt)|].
pose proof(Pass bs tx msg fence first X Rt)as(stop&_&_&_&Ptr&Align&Bound&_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(h&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
pose(builder:=BuilderKeyBuffer buf).
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- refine(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
pose proof Rt as(h0&_&_&_&H0&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-;intros;apply Keep;lia.
- refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _(proj1(proj2 C))(proj1(proj2(proj2 C))) (Pass bs tx msg fence first _(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first C))).
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(YiR s t hp stop ws item Cache Grow(Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Part W;apply Keep.
pose proof(YlB s hp ws item Base Cache b len Part);unfold YA in W;lia.
- refine(Yxr s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)L Rows _ _ BL LT).
+constructor;[exact H|exact Ptr|exact Align|exact(conj Grow Bound)|apply Keys;right;now left|apply Keys;do 2 right;now left|exact Dom|exact Byte|exact Keep].
+intros k I;apply Keys;do 3 right;exact I.
Qed.
Lemma YiWM(s t:T)p ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (p=YA1 \/p=YuQ \/p=YJG) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->Yj s ev 216=panSem.Word(n2w 0) ->YiV s ev ->YGM s ev rec ->YcC s ev rec ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcC t ev rec/\YiHO s t ev/\ Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s t bs tx.
Proof.
intros BL LT Which M Fr Lo Room St Zero Fit Log Full Run Flow.
apply(YiWL s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT Full(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) (YiWK s t p r Which M Run)).
intros hp H Lim.
{ destruct Which as[->|[->| ->]].
- exact(YiI1 s s t YA1 ev rec[]r hp(or_introl eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(YiI1 s s t YuQ ev rec[]r hp(or_intror eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(YiIr s s t ev rec[]r hp M Fr St H Lim Fit Log Full ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow). }
Qed.
End TrackCache.
End QcWJ.
Module QcWK.
Import QcWA Qda Qtk.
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
Import Qmq Qyx Qb3 Qbxj QeY Qat QiV Qb1 QU Qao QaE QQ Quz QaA QcWE QcQI QN Qar Qap QCh QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiWN(x y:T)child bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped x ->Ya x(strlit "child")child ->YH child ->YqJ x child ->Ybi x child msg ->evaluate(Yir,x)=(None,y) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot x y bs tx.
Proof.
intros BL LT M Ch Fr Ready Links Call Seed.
destruct Ready as[(A&B)|(bound&account&storage&Access&Le)].
{ destruct(YaD YF Yir x)as(k&Debit).
destruct(YeWH x y child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
split;[|exact(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y Seed D Byte(fun a _=>Mem a))].
exact(YiW1 cacheTag x y Yir None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT Call(fun q _=>Keys q)(fun a _=>Mem a)Seed). }
destruct Seed as(Rx&item&address&L& (Placed&C) &Gaps&Loc&High&Rows&Saved).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YFS x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose proof(YiM x bs tx msg fence first owns X Rt Rx)as Both.
assert(R:YqJ x child)by(right;exists bound,account,storage;auto).
split.
2:{ exact(YiVu x y child bs tx msg fence first bound account storage _ M Ch Fr Access Links Both(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call). }
destruct(YiI5 x y child bs tx msg fence first _ M Ch Fr R Links Both(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call)as(Post&Keep&_).
destruct(YhH2 bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)kb BL LT x y child bound account storage ws item L M Ch Fr Access Links Call C Rows)as(New&Final).
split;[exact(Yet y bs tx msg fence first X _ Post(fun b len A=>or_intror A))|].
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Final Saved))))).
- apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;right;right;right;right;right;split;reflexivity.
+pose proof(proj1 C)as(_&_&_&_&Base&_).
unfold YA;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Base;lia.
- exact(YP5 y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C))) (Yet y bs tx msg fence first owns _ Post(fun b len A=>or_introl A))).
Qed.
End TrackCache.
End QcWK.
Module QcWL.
Import Qda Qtk.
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
Import Qmq Qb3 Qat QUt QiV Qb1 QZ QA9 QU QC0 Qnn Qao QfI QaE QQ Quz Qwk Qto QcWE QcQE QcQH QcWJ QcQI QcWK QcQ5 QfL QlS QN Q84 Qae QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiWO(s t:S)child ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Y1V s ev rec ->YcC s ev rec ->Ya s(strlit "child")child ->YH child ->YqJ s child ->Ybi s child msg ->evaluate(Yke,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall b len,YcK s ev b len ->X b len) ->account_snapshot s t bs tx/\YcC t ev rec/\Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall b len,YcK t ev b len ->X b len).
Proof.
intros BL LT M Fr Low Gap Ready Full Ch Child Rdy Links Run Flow Seed Cover.
pose proof Seed as(Rt&item&address&L& (_&C) &_).
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_).
change(w2n hp<=scratchStart)in Hi.
rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YFS s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C)as Cache.
pose proof(YiM s bs tx msg fence first _ X Cache Rt)as Both.
destruct(YiI5 s a child bs tx msg fence first _ M Ch Child Rdy Links Both ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Roll)as(_&Keep&High).
assert(H:forall i,i<=232 ->Yj a ev i=Yj s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:Y1V a ev rec).
{ refine(YiI3 s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold YBe in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:Y1V c ev rec).
{ refine(YiI3 a c ev rec Ra(fun k _=>Y9I a c None k(proj1 Ma)Account) (YfRL a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YNn a c ev None(proj1 Ma)Ev Account).
intros j J;apply YfRE;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yn a hp)by(unfold Yn;rewrite(YfRX Yir s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yn c hp)by(unfold Yn;rewrite(Y9I a c None _(proj1 Ma)Account);exact Pa).
assert(W:forall w,Yep s ev w ->memory a w=memory s w).
{ intros w Q;pose proof(Yfg s ev rec Full)as Pair.
destruct(Yzx s ev rec hp w Pair Fr Ptr Q)as[Prev|[Band|[->| ->]]].
- destruct(YKS s ev rec hp w Pair Fr Ptr Q Prev)as(base&len&Seg&Cell).
exact(Keep base len w(or_intror(Cover base len(or_introl Seg)))Cell).
- apply High;lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia. }
assert(Fa:YcC a ev rec).
{ refine(Yoi s a ev rec Full(proj1(evaluate_invariants _ _ _ _ Roll))_ W).
intros l(h&H0&V);exists h;rewrite(YfRX Yir s a None(proj1 M)(or_introl eq_refl)Roll);auto. }
pose proof(YiHv a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YiHx s a c ev rec[]hp Fr Fa Pa Hi ltac:(intros p q I;inversion I) (YiHt a c ev rec Tail))as(Dc&Gc&Wc&_).
pose proof(Yoi a c ev rec Fa Dc Gc Wc)as Fc.
destruct(YiWN cacheTag s a child bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT M Ch Child Rdy Links Roll Seed)as(Sa&Snap).
pose proof(YiW1 cacheTag a c YoL None bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT Account(fun k _=>Y9I a c None k(proj1 Ma)Account) (fun w A=>proj1(proj2(proj2 Tail))w(or_introl A))Sa)as Sc.
destruct Rc as(St&Fit&Log&Zero).
destruct(YiWM cacheTag c t YA1 ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT(or_introl eq_refl) (YI _ _ _ _ Account Ma)Fr Low Gap St Zero Fit Log Fc End Flow Sc)as(Ft&Headers&Bundle&EndSnap).
split.
{ destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
exact(Ycg s a t bs tx Snap(Ycg a c t bs tx(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X a c Sa D B(fun w A=>proj1(proj2(proj2 Tail))w(or_introl A)))EndSnap)). }
refine(conj Ft(conj Bundle _)).
intros base len Q;apply Cover.
apply(proj1(YiHR s a ev(YiHP s a ev rec Full W))).
apply(proj1(YiHR a c ev(YiHP a c ev rec Fa Wc))).
exact(proj1(YiHR c t ev Headers)base len Q).
Qed.
End TrackCache.
End QcWL.
Module QcWM.
Import Qda.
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
Import QJN Qat QiV Qb1 QA9 QU QC0 QXn Qye Ql8 Qnn Qao QfI QbR Qql QaE QQ Qzs Quz Qov QcQH QcWL QcWJ QcQi QcWD QcW9 QcQ5 QJx QwJ QeK QN Qbc8 QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiWP(s u t:T)p child top parent prev rest r bs pl rows n bo arr tx log buf msg fence first ws kb:let builder:=BuilderKeyBuffer buf in let X:=Yoa s((child,top)::(parent,prev)::rest)in YaI s child top((parent,prev)::rest) ->Ys2 s msg ->YuH s ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Y1V u parent prev ->YcC u parent prev ->mapped u ->Ya u(strlit "child")child -> ((p=Yke/\YH child/\YqJ u child/\Ybi u child msg) \/ ((p=YlQ \/p=YAi) /\ Yer u parent prev bs pl rows n bo arr tx log builder msg fence first)) ->evaluate(p,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YiHO s u parent ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->account_snapshot u t bs tx/\YcC t parent prev/\YiVq cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Low Room Ready Full M Ch Cases Run Flow Prefix BL After Seed.
pose proof(proj1 Seed)as Ru.
destruct(YiHR s u parent Prefix)as(Back&Headers).
assert(Both:forall b len,YcK u parent b len ->X b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
assert(Chain:Ycx u bs tx msg fence first[(parent,prev)]).
{ exists X;split;[exact Ru|].
intros ev reg[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)). }
assert(LogSpace:Ykp u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Under.
assert(A:YcK u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists X;auto]. }
destruct Cases as[(-> &Fc&Rdy&Links)|(Which&I)].
{ destruct(YiWO cacheTag u t child parent prev r bs pl rows n bo arr tx log buf msg fence first ws kb X BL After M Fr Low Room Ready Full Ch Fc Rdy Links Run Flow Seed(fun b len A=>proj1(Both b len A)))as(Snap&Ft&Post&Cover).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,X;auto]. }
assert(Arms:exists tail,p=Seq Ydl tail/\(tail=YuQ \/tail=YJG)).
{ destruct Which as[->| ->];[exists YuQ|exists YJG];split;auto;reflexivity. }
destruct Arms as(tail& -> &Options).
destruct(Yqs Ydl tail _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(z&Merge&Tail).
destruct(YiIs u z child parent prev bs pl rows n bo arr tx log builder msg fence first M Fr Gap Ch I Ready Full Chain LogSpace Merge)as(_& (St&Fit&Log&Zero) &Fz&_).
destruct(YiVz cacheTag s u z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb C Floor Order Fr Gap Full M Ch I Merge Prefix After Seed)as(Snap&ws1&kb1&Y&Post&Old&New).
destruct(YiWM cacheTag z t tail parent prev r bs pl rows n bo arr tx log buf msg fence first ws1 kb1 Y BL After(or_intror Options) (YI _ _ _ _ Merge M)Fr Low Room St Zero Fit Log Fz Tail Flow Post)as(Ft&Keep&Final&EndSnap).
split;[exact(Ycg u z t bs tx Snap EndSnap)|].
split;[exact Ft|exists ws1,kb1,Y;split;[exact Final|split;[exact Old|]]].
intros b len A;exact(New b len(proj1(YiHR z t parent Keep)b len A)).
Qed.
End TrackCache.
End QcWM.
Module QcWN.
Import Qda.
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
Import Qb3 QUt Qag QXn Qr6 Qao QfI QaE QQ Qzs QdX Quz Qab QcWJ QcQA QcW9 QcQD QcQ5 Qb5T QN Qae QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Definition dispatch_names:=Eval vm_compute in call_closure 5000[] (QdX.callees Yef).
Local Definition YiWQ f:=existsb(fun g=>bool_decide(g=f))dispatch_names.
Lemma YiWR(s t:T)p r: (p=Yef \/p=Yke \/p=YlQ \/p=YAi) ->mapped s ->evaluate(p,s)=(r,t) ->forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(Yap k YiWQ _(p,s)(proj1 M)_ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->|[->| ->]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.
Theorem YiWS(x s u v t:T)p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->Yl u=Yl s ->YH parent ->evaluate(Yef,s)=(r,t) -> (p=Yke \/p=YlQ \/p=YAi) ->evaluate(p,u)=(o,v) ->pop_tail v t parent prev ->YcC v parent prev ->YiVq cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->account_snapshot v t bs tx/\YcC t parent prev/\ YiVq cacheTag x t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros BL LT M Eq Fr Run Which Arm Tail Full(ws&kb&Y&Bundle&Old&New).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Eq).
assert(Byte:be t=be v).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Arm)as(_&_&Bv&_).
rewrite Bt,Bv;exact(f_equal be(eq_sym Eq)). }
assert(Keys:forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals v)k).
{ intros k I;rewrite(YiWR s t _ _(or_introl eq_refl)M Run k I), (YiWR u v _ _(or_intror Which)Mu Arm k I).
now rewrite(f_equal globals Eq:globals u=globals s). }
assert(Effects:forall hp,Yn v hp ->w2n hp<=scratchStart -> (forall a,w2n a+8<=w2n hp ->memory t a=memory v a) /\ YUk v v t parent[] /\forall bs tx msg fence first,Ycc v t bs tx msg fence first).
{ intros hp Ptr Hi;destruct Tail as(D&G&W&Pass).
split;[intros a A;apply W;left;lia|].
split;[refine(conj D(conj G(conj _ _)))|exact Pass].
- intros a Q;apply W;destruct(Yzx v parent prev hp a(Yfg v parent prev Full)Fr Ptr Q)as[A|A];[left;lia|now right].
- intros p0 q I;inversion I. }
destruct(YiWL cacheTag v t parent prev bs pl rows n bo arr tx log buf msg fence first ws kb Y BL LT Full Byte Keys Effects Bundle)as(Ft&Headers&Next&Snap).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,Y;split;[exact Next|split;[exact Old|]]].
intros b len A;exact(New b len(proj1(YiHR v t parent Headers)b len A)).
Qed.
End TrackCache.
End QcWN.
Module QcWO.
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
Import QaC QfR Qmq Qb3 QeY Qbgb Qat QfI QaE QP5 Qe8 Qji Qab QTX QcWJ QfL QaL QN Qay QaT Qae QcI Qcu QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiWT(en x:S)parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcC en parent prev ->Yl x=Yl(YfL en parent prev) ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT Full Eq Seed.
set(u:=YfL en parent prev)in*.
refine(proj1(proj2(proj2(YiWL cacheTag en x parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT Full(f_equal be Eq)_ _ Seed)))).
- intros k I;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,YfL;cbn[set_global set_globals globals].
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros h H Lim.
assert(Same:memory x=memory en)by exact(f_equal memory Eq).
split;[intros;now rewrite Same|split].
+refine(conj(f_equal memaddrs Eq)(conj _(conj _ _))).
*intros low(hp&P&Bound);exists hp;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
*intros;now rewrite Same.
*intros;now rewrite Same.
+intros b t m f g;exact(Yfa en u x b t m f g(proj1(YgjM en parent prev b t m f g)) (Ya3 u x b t m f g Eq)).
Qed.
Lemma YiWU(en x:S)parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yaw en ->w2n(YD bs)+59<=w2n tx ->Yl x=Yl(YfL en parent prev) ->YeT x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros(_&item&addr&rows0& (_&C) &_)Links Gap Eq.
pose(builder:=BuilderKeyBuffer buf).
pose proof(YFS en ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(R:Yam en bs pl rows n bo arr tx log builder msg fence first)by(exact(Yet en bs tx msg fence first _ _ Rt(fun b len A=>or_introl A))).
set(u:=YfL en parent prev).
assert(U:Yaw u).
{ intros b t B T;unfold u,YfL in B,T;cbn[set_global set_globals globals]in B,T;rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order&Fields&Block).
assert(Keep:forall h,Yn en h ->Yn u h).
{ intros h H;unfold Yn,u,YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h&r&H&Slot&Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(Yid en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h&r&H&Slot&Tr&W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(Yid en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YS bs pl rows n bo arr tx log builder fence first).
exact(Ya3 u x bs tx msg fence first Eq O(proj1(YgjM en parent prev bs tx msg fence first)O R)). }
split.
- exact(Yvx x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycb u x Eq U)Gap).
- split.
+exact(Yi1X x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1X x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End TrackCache.
End QcWO.
Module QcWP.
Import Qda Qtk.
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
Import Qbzu QiV Qb1 QU QXn Qr6 Qao QfI QbR QaG QaE QQ QP5 Qzs Quz Qwk Qab Qov QcQf QcQH QcQe QcQJ QcWM QcW9 QcWN QcWO QcQD QcQ5 QJx QwJ QfL QB8 QN Qay Qcu QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiWV(x en mid u:S)parent prev:YiHO x en parent ->YcC en parent prev -> (forall a,Yep en parent a ->memory mid a=memory en a) ->Yl u=Yl(YfL mid parent prev) ->YiHO x u parent.
Proof.
intros(D&L&Tab&Vec)Full W Eq.
assert(Same:memory u=memory mid)by exact(f_equal memory Eq).
destruct(YiHP en u parent prev Full ltac:(intros;rewrite Same;auto))as(D1&L1&Tab1&Vec1).
split;[now rewrite D1|split;[now rewrite L1|split]].
- intros t Slot i Bound;rewrite(Tab1 t Slot i Bound);apply Tab;[now rewrite<-D1|exact Bound].
- intros t Slot i Bound;rewrite(Vec1 t Slot i Bound);apply Vec;[now rewrite<-L1|exact Bound].
Qed.
Theorem YiWW(x en mid s u v last:S)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb empty p o r:let X:=Yoa x((child,top)::(parent,prev)::rest)in YaI x child top((parent,prev)::rest) ->Ys2 x msg ->YuH x ->mapped s ->YH child ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl u=Yl s ->Ya u(strlit "child")child ->YiIl en parent ->YiV en parent ->YGM en parent prev ->Y8h en parent prev rest bs tx msg fence first ->YiI8 en bs tx msg fence first ->YiHO x en parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->Yl u=Yl(YfL mid parent prev) -> ((p=Yke/\YqJ mid child/\Ybi mid child msg) \/ ((p=YlQ \/p=YAi) /\Yaw mid)) ->evaluate(Yef,s)=(r,last) ->evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->pop_tail v last parent prev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->Ydh cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X ->account_snapshot mid last bs tx/\YcC last parent prev/\YiVq cacheTag x last child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C Floor Order M Fc Fr Gap Low Room Ev Cur E Eq Ch Out Fit0 Log0 Resources Roots Prefix Effect Sw Arms Dispatch Run Flow Tail BL LT Addr Seed.
assert(G:globals u=globals s)by exact(f_equal globals Eq).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Eq).
destruct(YiIo en mid u child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw Out Fit0 Log0 Resources Roots)as(Fit&Log&Full&Pl&Zero&_).
assert(Ready:Y1V u parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YE in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YE;now rewrite G. }
pose proof Effect as(_& (Full0& (D&Grow&W&_) &_) &_).
pose proof(Yoi en mid parent prev Full0 D Grow W)as FullMid.
pose proof(YiWT cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT FullMid Sw Seed)as SeedU.
assert(Which:p=Yke \/p=YlQ \/p=YAi)by tauto.
assert(Body:account_snapshot u v bs tx/\YcC v parent prev/\YiVq cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ refine(YiWP cacheTag x u v p child top parent prev rest o bs pl rows n bo arr tx log buf msg fence first ws kb C Floor Order Fr Gap Low Room Ready Full Mu Ch _ Run Flow(YiWV x en mid u parent prev Prefix Full0 W Sw)BL LT SeedU).
destruct Arms as[(Bad&R&L)|(Good&Success)].
- left;exact(conj Bad(conj Fc(conj(Yfrr mid u child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R) (Yoq mid u child msg(f_equal memory Sw)L)))).
- right;exact(conj Good(conj(proj1 Ready)(YiWU cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X Seed Success Addr Sw))). }
destruct Body as(Snap&Fv&Bv).
destruct(YiWS cacheTag x s u v last p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first BL LT M Eq Fr Dispatch Which Run Tail Fv Bv)as(EndSnap&Post).
split;[|exact Post].
refine(Ycg mid u last bs tx _(Ycg u v last bs tx Snap EndSnap)).
exact(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X mid u Seed(f_equal memaddrs Sw)(f_equal be Sw)(fun a _=>f_equal(fun m=>m a)(f_equal memory Sw:memory u=memory mid))).
Qed.
End TrackCache.
End QcWP.
Module QcWQ.
Import Qda.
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
Import Qve Qbzu QiV Qb1 QZ QU QXn Qjk Qcw Qnn Qc1 Qao QfI QbR QaE QQ QP5 Qzs Quz Qac Qab QmM Qov QcQq QcQY QcQb QcQf QcQo QcQe QcQp QcQJ QcWP QcW9 QcQk QcQ5 QJx QwJ QfL QB8 QlS QN QSd SiteTracker Qay Qcu.
Import QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiWX(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=let X:=Yoa base((child,rec)::(parent,prev)::rest)in forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->YaI en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjd en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcA,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->forall ws kb,Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,Ydh cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.
Lemma YiWY(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws kb:let X:=Yoa base((child,rec)::(parent,prev)::rest)in YaI base child rec((parent,prev)::rest) ->Ys2 base msg ->YuH base ->YiHO base en parent ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->Yaw en ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->mapped en ->YaI en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->YH child ->w2n child+280<=w2n parent ->YiIl en parent ->YiIk en child parent ->YiV en parent ->YGM en parent prev ->YcC en parent prev ->Y8h en parent prev rest bs tx msg fence first ->YiI8 en bs tx msg fence first ->Ybi en child msg -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcC en p r) -> (forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child) ->YiJ5 en parent prev rec ->YiJ8 en z child rec parent prev rest bs tx msg fence first ->YiWX base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->account_snapshot en z bs tx/\YcC z parent prev/\YiVq cacheTag base z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C0 Floor Order Prefix BL LT Addr Links Seed M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Pack Restore Output Sites Deposit.
pose proof Chain as(A&R&Sp).
assert(Link:exists kind message,Yjd en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct(YiIy en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)as(s&last&At&Ev&Cur&Ch&K&Msg&E&Switch&Call&End).
assert(Window:kind<>n2w 2 ->forall p v,(p=Yke \/p=YlQ) ->evaluate(p,s)=(None,v) ->YxJ v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_&Eq&Off&Size)|(Bad&_)];[|contradiction].
exact(YiJ7 en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size Which Done(YiIn en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YiJ4 en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)Ev K Ch E At Fr Low Gap Flow Call Window)as(p&x&v&o&Eq&C&CaseP&Path&Body&Out&Tail).
assert(Which:p=Yke \/p=YlQ \/p=YAi)by tauto.
assert(Middle:exists mid ws1 kb1,Yl x=Yl(YfL mid parent prev) /\ deposit_effect en mid child parent prev rest bs tx msg fence first/\ ((p=Yke/\YqJ mid child/\Ybi mid child msg) \/ ((p=YlQ \/p=YAi) /\Yaw mid)) /\ Ydh cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx).
{ destruct Switch as[(_&F&_)|(Two&sn&mid&Path0&F&K0&Ch0&Msg0&Pre&Saved&Sw)].
- exists en,ws,kb;split;[exact(eq_trans Eq F)|split].
+split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full|split].
*split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
*split;[intros Q Qr;exists Q;split;[exact Qr|intros;assumption]|intros;assumption].
+split;[|exact(conj Seed(Yji en bs tx))].
destruct Which as[Bad|Good];[left;exact(conj Bad(conj(proj1 Support)Child0))|right;auto].
- subst kind.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)as(_& (High&Pass&Park) &Fail&Success).
destruct(Deposit result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved ws kb Seed)as(ws1&kb1&New).
destruct(YiIh en sn mid M F Pre)as(Dom&Grow).
exists mid,ws1,kb1;split;[exact(eq_trans Eq Sw)|split].
+exact(conj High(YiId en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park)).
+split;[|exact New].
assert(E160:Yj s child 160=Yj mid child 160)by(unfold Yj;now rewrite(f_equal memory Sw:memory s=memory mid)).
destruct CaseP as[(_& [(NZ&Bad)|(Zero&Good)])|(Ne&_)].
*left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite<-E160]].
*right;split;[now right|apply Success;now rewrite<-E160].
*exact(False_rect _(Ne eq_refl)). }
destruct Middle as(mid&ws1&kb1&Sw&Effect&Arms&New&Snap).
destruct(YiWW cacheTag base en mid s x v last child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ws1 kb1 empty p o(Some result)C0 Floor Order(path_mapped _ _ _ _ M At)Fc Fr Above Low Gap Ev Cur E Eq C ParentOut Fit Log Resources Roots Prefix Effect Sw Arms Call Body Out Tail BL LT Addr New)as(More&Packet&a&b&Y&Bundle&Old&Covers).
split;[exact(Yd3 en last z bs tx(eq_sym End)(Ycg en mid last bs tx Snap More))|].
split.
- exact(Yoi last z parent prev Packet(f_equal memaddrs(eq_sym End))ltac:(intros l;rewrite(f_equal globals End:globals last=globals z);trivial)ltac:(intros;rewrite(f_equal memory End:memory last=memory z);reflexivity)).
- exists a,b,Y;split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(eq_sym End)Bundle)|].
split;[exact Old|].
intros q len Part;apply Covers;unfold Qnn.YcK,YeP,Yj in*.
rewrite(f_equal memory End:memory last=memory z);exact Part.
Qed.
End TrackCache.
End QcWQ.
Module QcWR.
Import Qda.
Import SourceSemantics Parameters.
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
Import QbXK Qbgi Qbgj QZ QU Qdw Qjk Qcw Qc1 Qao QbR QQ Qab QcWI QcWG QcWQ QwJ QfL QN SiteTracker Qcu.
Import QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiWZ(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=let X:=Yoa base((child,rec)::(parent,prev)::rest)in forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->YaI en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjd en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcA,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->returned_deposit en en mid child message ->forall ws kb,Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,Ydh cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.
Theorem YiWa base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped en ->YH child ->Yaw en ->YbV bs tx log bo arr floor ->YiWZ base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiWX cacheTag base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Fc Links Bounds Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved ws kb Seed.
destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ exists ws,kb.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(YgMY sn mid child Ms K C Err Pre)as(e&w&E&W&End).
exact(YiW9 cacheTag en mid bs pl rows n bo arr tx log buf msg fence first floor ws kb _ M Links Bounds(ex_intro _ e(ex_intro _ w(conj(eq_trans E Eq)(conj W End))))Seed). }
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(Ygk1 Qcw.finish_body en sn mid child message(Yaa _ _ _ _ Path) (proj1 M)K C Msg Z Pre)as(d&done&At&Kid&Name&Frame&Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv&Body&End)|(err&h&last&Body&Hit&Err&Caught&Handler&End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
exact(Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved Ret ws kb Seed).
- exists ws,kb.
exact(YiWH cacheTag en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb _ M Fc(proj1 Chain)Empty Links Bounds F Body Caught Err Handler End Seed).
Qed.
End TrackCache.
End QcWR.
Module QcWS.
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
Import QaC Qhr Qkx Qve QgW QbsI Qbzu Qbzv QcM Qat QZ QdQ Qdw QZy Qgi Qfb Qcw Qgc QUM Qan QcX Qaa FrameIterationWork Qao QfI QbR QaG QaU Qm4 QaX QQ QbF QCZ Qto Qcp QJ Qb0 Qab QjP Qov QlL Qup QcWR QcQY QcQs QcR0 QcQe Qum Q5T QcQp QcQJ QcTc QcQx Q7N QcWQ QcWH QcQ5 QJx QwJ QfL QB8 QN QG Qa3 Qay Qu5 Qru Qcu Qad.
Import QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiWb(start x y:T)bs pl rows n bo arr tx log buf msg fence first:=forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Ya6 y parent prev ->Yd9 x y parent prev ->forall mid ep en result z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached YR(dec_clock x)Qcw.finish_body en ->Yl en=Yl ep ->mapped en ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->forall ws kb,Ya5 start ws ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa x((child,rec)::(parent,prev)::rest)) ->reached QG.entry_call start Qcw.finish_body en ->YH child ->Yaw en ->YbC en log -> (exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->forall message key,Yj en message 32=panSem.Word key ->w2n child+280<=w2n(message+n2w 32)%w ->Yci en bs tx msg fence first key ->YiQq cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa x((child,rec)::(parent,prev)::rest)).
Theorem YiWc(start x y:T)bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YbC x log ->mapped x ->YbX start x ->Yvh start x ->YsS x bs tx msg fence first ->Ys2 x msg ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->w2n(YD bs)+59<=w2n tx ->Yaw x ->YbV bs tx log bo arr floor ->YuH x ->You bs tx msg fence first x ->YiJV x y bs pl rows n bo arr tx log buf msg fence first ->YiIV start(clock y) ->YiIR start ->YiJP x ->YiJQ start x y ->YiWb start x y bs pl rows n bo arr tx log buf msg fence first ->YiWD cacheTag start x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Order Keys Sites Get Clear Saved Support Deposit child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed.
assert(Before:YcC x parent prev).
{ destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
exact(Packets parent prev(or_introl eq_refl)). }
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymt _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiJC start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YE in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y8h en parent prev rest bs tx msg fence first).
{ refine(YiI9 x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(RootEn:YiI8 en bs tx msg fence first).
{ exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Yoi x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfDl start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(YcNQ x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yy)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:YiV en parent).
{ unfold YiV,Ybk in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YGM en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhKU x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(Yh6L start x en child rec _ Bank Chain(YcS _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Parent:memory x rec=panSem.Word parent/\Yj x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail&E0);injection E0 as<- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent&Previous).
pose proof(proj1(proj1(YaM _ _ _ N)))as Fc.
assert(Finish:Yah(Some result))by(destruct Flow as[(rv& ->)|(exn& ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YiIV start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn&Fields&Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
pose proof(YiIm start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YiJ6 start x en child rec parent prev rest Bank Chain(Saved parent rec B Parent)(YcS _ _ _ Ex)Fr High)as Output.
assert(EntryKey:Yi0A bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(YcS _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaM _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yj en rec i=Yj x rec i).
{ intros i Small;unfold Yj;apply(proj1 High);change(w2n Yy)with scratchStart.
destruct Fc as(_&Roof&_);rewrite Yo by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Ycf x en bs tx msg fence first key Move Held))].
unfold Yj;rewrite(proj1 High);[exact Cell|change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->YSZ en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi1W x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(YeXo mid ep(proj1 Mm)Call)as[Same|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
+rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+destruct(YiJB e last W)as[->|(snap&cnt&_&Name0&Lt)].
*assert(Eq0:Yl en=Yl x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
*rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YiJK en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
pose proof Geo as(BL&LT&BA&AT&_).
refine(YiWY cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws0 kb0 Chain Floor Order(YiHP x en parent prev Before W0)BL ltac:(lia)Addr LinksEn Seed Me Ce WordEn Fr PrevLow Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn(ChildEn Fc Child0) (YiIe x en root stack child rec parent prev rest bs tx msg fence first N ltac:(destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets)High Transfer)Restore Output(YiJL start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Ms Base Low HitEn Cursor RtEn GetZ Clear Addr(Ymv YR(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths) (YiWa cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Me Fc LinksEn Geo _)).
intros rv message empty0 Flow0 Run0 Chain0 Empty0 Link sn done Path Eq K Ch0 Msg0 Pre Saved0 Ret ws1 kb1 Unused.
destruct(EntryKey(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))as(key&Slot&AboveKey&Held).
exact(YiQr cacheTag en done child message bs pl rows n bo arr tx log buf msg fence first ws0 kb0 _ BL ltac:(lia)Me(proj1 Chain0)Fc LinksEn Ret Seed(Deposit child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed HitEn Fc LinksEn(Ymv YR(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)Cursor message key Slot AboveKey Held)).
Qed.
End TrackCache.
End QcWS.
Module QcWT.
Import Qjx QcQy.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu Qdw Qaw Qcn FrameIterationWork Qa5 Qah Qcs Qbr QaR QQ QaI Qac Qai QaA QJ Qab QiH QhE Qup Qum QcWH QcWS Qqt Qrc Qgw QcL1 QY QN QG Qap Qay.
Import QlU Qau QcTR.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiWd(start head:T) (lower:N) (bs pl rows n bo arr tx log buf msg fence first:word 64) (Live:T->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yl y<>Yl x ->YbE(dec_clock x)y j ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y/\ YiWE x y bs pl rows n bo arr tx log buf msg fence first.
Theorem YiWe input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->cut<=high ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx -> (forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->high+1<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yl y<>Yl x ->YbE(dec_clock x)y j -> (forall cacheTag,YiWb cacheTag start x y bs pl rows n bo arr tx log buf msg fence first)) ->YiWd start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr Deposit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
assert(Low:cut+1<=clock y)by lia.
pose proof Head as((Bx&Keys) &_&_&Journal).
destruct(Journal Pre Lx x eq_refl)as(_&Sponge&BL&LT&Warm&Links0&Links&Names).
refine(YiWF input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor x y j D Layout U P Res H Pre On Run Ony Low Bx Step Inv Links Geo _).
pose proof Inv as(Full&Floor&Own&Order&_).
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJN input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
pose proof(reached_trans _ _ _ _ _ _ H(Yck head x Pre))as HitX.
intro cacheTag.
refine(YiWc cacheTag start x y bs pl rows n bo arr tx log buf msg fence first floor M Base Sponge Names(path_mapped _ _ _ _ M HitX)Bx Full Own Floor Warm Addr Links Geo Order Keys _(YiIW input ctxt s0 k(cut+1) (clock y)D U P Low) (YiIS input ctxt s0 k D)Saved Support(Deposit x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag)).
intros child rec parent prev rest Chain Fr Gap St Obs Before count Name Pos.
destruct(YiOe input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first D HitX Chain ltac:(lia)Inv)as(ws&kb&_&_&_&item&address&L&_&_&_&_&Rows&Sep).
refine(Yi2U x _ bs pl rows n bo arr tx log buf address msg fence first(w2n tx)L Rows _).
intros r I b len c size(p&q&J&Seg)Part.
apply(Sep r I b len c size);[left;exists p,q;split;[now right|now left]|exact Part].
Qed.
End QcWT.
