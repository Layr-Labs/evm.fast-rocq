From Candidate Require Import ProofBatch0096 ProofBatch0093 ProofBatch0000 ProofBatch0007 ProofBatch0054 ProofBatch0071 ProofBatch0057 ProofBatch0002 ProofBatch0040 ProofBatch0047 ProofBatch0011 ProofBatch0056 ProofBatch0055 ProofBatch0021 ProofBatch0006 ProofBatch0023 ProofBatch0073 ProofBatch0046 ProofBatch0012 ProofBatch0024 ProofBatch0058 ProofBatch0063 ProofBatch0039 ProofBatch0003 ProofBatch0080 ProofBatch0044 ProofBatch0062 ProofBatch0092 ProofBatch0043 ProofBatch0053 ProofBatch0066 ProofBatch0074 ProofBatch0034 ProofBatch0025 ProofBatch0089 ProofBatch0013 ProofBatch0001 ProofBatch0088 ProofBatch0035 ProofBatch0026 ProofBatch0051 ProofBatch0095 ProofBatch0075 ProofBatch0094 ProofBatch0086 ProofBatch0076 ProofBatch0045 ProofBatch0004 ProofBatch0060 ProofBatch0022 ProofBatch0078 ProofBatch0059 ProofBatch0072 ProofBatch0005 ProofBatch0085 ProofBatch0090 ProofBatch0083 ProofBatch0065 ProofBatch0036 ProofBatch0014 ProofBatch0082 ProofBatch0077 ProofBatch0067 ProofBatch0081 ProofBatch0064 ProofBatch0061 ProofBatch0084 ProofBatch0091 ProofBatch0010 ProofBatch0009 ProofBatch0037 ProofBatch0032 ProofBatch0041 ProofBatch0018 ProofBatch0019 ProofBatch0028 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module QbZM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbZL QbZK QbTC QU Qap QaC Qw2 QQ QJG QFk Qcg Qac QPP QIw QN Qaq Qas QC6 Qad QeP Qcp.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Lemma YgVR {F}(s t:state 64 F)tx hp log kb target registry addr:
mapped s ->YmG s tx hp log kb target registry ->w2n log+YJ<=w2n hp ->
Ya s(strlit "outer")(Yx target) ->
Ya s(strlit "addr")addr ->evaluate(Ypo,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M(_&_&Base&Al&H&Fit&J&Cap& (Tr&Far&_) &_)Bound T K Run.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeKd mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner")
(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YQ _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaP en h target).
{ apply(YqI en hp h target);[apply(Yep s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YBL s hp target b len Tr Seg);unfold YB in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G by(cbn;tauto);exact J).
assert(Cen:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Gl,G by(cbn;tauto);exact Cap).
rewrite(journal_word en fin h log target addr hp rv Me He(proj2 Span)Re Far ltac:(lia)Jen Cen Tab Key Val Ev a High).
rewrite(f_equal(@memory 64 _)Entry:memory en=memory mid).
exact(YbKS s mid(strlit "inner")hp M H Fit Alloc a High).
Qed.
End QbZM.

Module QbZN.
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
Import QaB QbTL QeE QY QT Qah QU Qawv QcN QKv QOc QK4 QZ QpK Qzw Qa9 QaC QaH QQ QJG QFk Qab Qadh QJ Qac QZe QiX QiH QPP QIw Qbj QaI QN Qaq Qyw Qas Qib QMw QD0 QC6 Qad QeP Qcp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Permutation.
Import lemmas.
Theorem YgVS {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
w2n Yz<=w2n key ->w2n key+Yau outer<=dimword 64 ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
Yau row=Yau outer/\YaP t top row/\(forall b n,w2n b+n<=w2n hp ->Yav(fun c len=>c=b/\len=n)outer ->Yav(fun c len=>c=b/\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YU b n log YJ ->
Yav(fun c len=>c=b/\len=n)outer ->YB b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away High KeyFit M T K V Run.
destruct(YYa _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiI s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(R:YaP en next outer)by exact(YqI en hp next outer(Yep s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YGk(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYn en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,Yx r=Yx outer/\Yau r=Yau outer/\YaP fin top r/\(forall b n,w2n b+n<=w2n hp ->Yav(fun c len=>c=b/\len=n)outer ->Yav(fun c len=>c=b/\len=n)r)).
{ destruct(YdG9 en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[Same|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj eq_refl(conj eq_refl(conj(YqI fin next top outer Same More)(fun b n _ D=>D)))).
+unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(Yd7C fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r&Id&Width&Done&Disjoint);exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(Yh3 fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(Yl t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(YGT en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(Yfg _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold YB in Cell;unfold YU in ApartLog;lia.
Qed.


Theorem YgVT {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
YaP s hp target ->w2n Yz<=w2n key ->w2n key+Yau target<=dimword 64 ->
Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
YcY s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
owns log YJ ->evaluate((Yh guestFn_jset),s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
YaP t top row/\YcY t top owns(row::peers) /\
(forall b len a,owns b len ->YU b len log YJ ->YB b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr High KeyFit T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yav(fun b n=>b=log/\n=YJ)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_&_&End).
destruct(YgVS s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away High KeyFit M T K V Run)
as(top&row&P&A&Grow&Id&Width&Done&Apart&Keep).
assert(Each:forall q b len,List.In q peers ->YZ q b len ->
(88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\YU b len log YJ/\
Yav(fun c k=>c=b/\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base&W&Wide&Rep) &Gap).
split;[exact(YcA s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YU in*;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L&N&E) &Gap&S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YeZI.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YkD s t hp top owns peers
(YwK s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+exact(proj1 Done).
+intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+intros q I _.
assert(Gap:Yav(YZ q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_&_&E) &_&S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L&N&E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.

Theorem YgVU {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
YaP s hp target ->w2n Yz<=w2n key ->w2n key+Yau target<=dimword 64 ->
Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->
YcY s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
owns log YJ ->evaluate(Ypo,s)=(None,t) ->
exists top row src,Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
Yx src=hp/\Yau src=32/\YaP t top src/\Yd6 t(Yx src) /\
Ya t(strlit "inner")(Yx src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
YcY t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yx src<>Yx q) /\
(forall b len a,owns b len ->YU b len log YJ ->YB b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Run.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeKd mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YQ _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:YcY en h owns(target::src::peers)).
{ eapply(YkD mid en h h owns _(YeZ5 mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaP en h target).
{ apply(YqI en hp h target);[apply(Yep s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YBL s hp target b len Tr Seg);unfold YB in W;lia. }
assert(Ne':forall q,List.In q(src::peers) ->Yx target<>Yx q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YgVT en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re High KeyFit Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)
as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Same:forall b len a,YZ src b len ->YB b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yl t)a=memory(Yl mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yan mid(Yx src)24(n2w 0))by(rewrite Addr;exact(YeKo s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeL8 mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(YqI t h top src(Yep mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yd6,Yj;rewrite(Same(Yx src)88);[exact Empty|left;auto|].
unfold YB;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(Qzw.kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(Qzw.kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(YkD fin t top top owns _(YeZ5 fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YB in W;lia))).
-- intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(YcA s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YB in W;lia))).
Qed.

Theorem YgVV {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
YaP s hp target ->w2n Yz<=w2n key ->w2n key+Yau target<=dimword 64 ->
Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->
YcY s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
owns log YJ ->Ya s(strlit "key")valuekey ->
eval s YDk=Some(ValWord(n2w 1)) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
exists top row src,Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
Yx src=hp/\Yau src=32/\YaP t top src/\
YcY t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yx src<>Yx q) /\
(forall b len a,owns b len ->YU b len log YJ ->YB b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log KV Guard Run.
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Ypo,s)=(None,u))in Sel.
destruct(YgVU s u hp log target key owns peers M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Sel)
as(h&row&src&Ptr&A&Grow&Id&Width&Addr&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y46 k ->keeps_key k Ydj Ypo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yap _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgJ8 u t h log src valuekey ret owns(row::peers) (YQ _ _ _ _ Sel M)Ptr(proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)
as(top&updated&Pt&At&Span&Eq&W&Rt&Gt&Keep' &Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QbZN.

Module QbZO.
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
Import QaA QaB QbTF QbZK QbTH QbZM QbTC QbTJ QbZN QbTZ QbTY QbTU QbTD QeE Qar QY Qah QU QK4 QMz QrP Qap Qa9 QaC QQ Qcg QbL Qb9 QaI QN Qas QD0 QC6 QaQ Qad Qbt QaW Qcp Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import panProps.
Import Parameters.
Theorem YgVW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YFE s tx prior log kb address lo items hp outer registry count ->
w2n log+YJ<=w2n tx ->(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
YEL s ->YH ev ->Ya3 s ev rec ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->Ya3 t ev rec/\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YJ<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YSd outer active).
assert(Group:YcY s hp owns(outer::(items++rest))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrK _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))]. }
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Ypo,s)=(None,u))in Sel.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
assert(SizeOuter:Yau outer=20).
{ destruct(Ybl _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya7 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
assert(Use:w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+Yau outer<=dimword 64))by(now rewrite SizeOuter).
destruct(match Use with
|or_introl Early=>YgJ6 s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro
(YgJT s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log Sel
|or_intror Hi=>YgVU s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro
(proj1 Hi) (proj2 Hi)Table Addr Group Diff Bounds Log Sel
end)
as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y46 k ->keeps_key k Ydj Ypo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
split.
2:{ intros watch High.
rewrite<-(YgVR s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgVQ u t h log src kb ret(YQ _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YgJ1 u t h log src kb ret ev rec(YQ _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr
(YgJ4 s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[YDk evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcX _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yx r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yx r))s)in*.
assert(T:Ya u(strlit "inner")(Yx r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YgVQ u t hp log r kb ret M H Fit(Yh3 s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YgJ1 u t hp log r kb ret ev rec M H Fit(Yh3 s u hp r eq_refl Tr)Far Room Fr(Yqi s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QbZO.

Module QbZP.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qeb QaA Qbd Qar QY QT QU Qno QZ Qail Qg6 QaH QQ QgD Qgr Qac Qaic QaI Qaq Qas QaQ Qad QaW Qcp.

Open Scope N_scope.

Definition YgVX {F}(s:state 64 F)base off bytes key:=
exists hp row,Yo s hp/\Yan s base off(Yx row) /\
YaP s hp row/\Yau row=bytes/\Ydc0 s hp row key.




Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)
(msg fence first:word 64)(owner:message_table_owner)(spec:record_table)
(record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>YgVX st base(record_offset spec)bytes key).



End RuntimeMark.
End QbZP.

Module QbZQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qar Qeb QaB Qcw QT QU QQ QnT QMe Qab Qgr QJ Qac QaI QN QaQ Qae QaW QaA Qbj Qa1 Qnx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Import Q7R QkB QhE Qb8 QajC QwC Qgr Qap QaR Qbz.
Import Parameters.
Import QbQj QiL QOs QUm Qg6 Qb9E Qb9H Qaq.
Import finite_map.
Import Qb9J Qnw.
Section BlockRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation Tables:=(@Yg9M F bs pl rows n bo arr tx log builder msg fence first child).
Theorem YgVY(s t:state 64 F)key rv:
YH child ->mapped s ->Tables s ->Ya s(strlit "addr")key ->
(((YcG s bs/\w2n Yz<=w2n key/\w2n key+20<=dimword 64) \/YXn s bs key) \/Ye2 s bs 72 20 key) ->
(forall en last,reached block_lookup_tail s after_block_read en ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Tables en ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Tables last) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros Fr M Seed Key Query Witness Run.
destruct(Yph _ _ s t key rv(reached_root _ _) (proj1 M)Key Run)
as[Eq|(en&fin&before&last&v&Site&Frame&K&Record&Next&Kb&Wsite&Read&Exit)].
- exact(Yg9N _ _ _ _ _ _ _ _ _ _ _ _ _ s t Eq Seed).
- pose proof(Yg9N _ _ _ _ _ _ _ _ _ _ _ _ _ s en Frame Seed)as(R&Links&floor&a&b&Room&Rows).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
destruct(YEl en bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(hp&H&Al&Fit&Rebased).
pose proof(YdCv en fin bs pl rows n bo arr tx log builder msg fence first hp child a b key v Me R H Fr Rebased(proj1 Links)(proj2 Links)K Record)as Preserved.
assert(Rt:Yam fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[[(Index&High&End)|Heap]|Resident].
- exact(proj1(Y7g en fin bs pl rows n bo arr tx log builder msg fence first key v R
(Ynh s en bs Frame Index)High End Me K Record)).
- exact(YdcL en fin bs pl rows n bo arr tx log builder msg fence first key v R
(YDD s en bs key Frame Heap)Me K Record).
- exact(proj1(Yg9K en fin bs pl rows n bo arr tx log builder msg fence first key v Me R(YnC s en bs 72 20 key Frame Resident)K Record)). }
assert(Lt:Ybg fin child msg).
{ pose proof R as(_&_&_&_&_&_&_&_&_&Lo&Hi&_).
apply(Yde7 en fin child msg fence first Fr Lo Hi);[| |exact Links].
- exact(Yf5U en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record).
- intros addr Low End;exact(Yf5v en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record
fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia)). }
assert(Post:Tables fin)by(split;[exact Rt|split;[exact Lt|exists hp,a,b;auto]]).
assert(Scratch:FLOOKUP(globals before)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ change(FLOOKUP(globals(Yl before))(strlit "scratch_ptr")=FLOOKUP(globals(Yl s))(strlit "scratch_ptr"));rewrite Next,<-Frame.
apply(proj1(Yf5z en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record));unfold YwR;cbn[List.map List.In];tauto. }
exact(Yg9N _ _ _ _ _ _ _ _ _ _ _ _ _ last t Exit
(Witness before last Wsite Kb Scratch(Yg9N _ _ _ _ _ _ _ _ _ _ _ _ _ fin before Next Post)Read)).
Qed.


End BlockRows.
End QbZQ.

Module QbZR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qar Qeb QaB Qcw QT QU QQ QnT QMe Qab Qgr QJ Qac QaI QN QaQ Qae QaW QaA Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Import Q7R QkB QhE Qb8 QajC QwC Qgr Qap QaR Qbz.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QbQj QMy QZA Qad QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas.
Local Opaque guestAst.
Theorem YgVZ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first child nib sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock last ->
Yg9M bs pl rows n bo arr tx log builder msg fence first child en ->
w2n YG<=w2n bs ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YH child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
(forall off,off=168 \/off=176 ->w2n bs<=w2n(Yaa(memory en)child off)) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->
Yg9M bs pl rows n bo arr tx log builder msg fence first child last.
Proof.
intros D start Site U P Time(Tables&Links&floor&a&b&Room&Rows)Sponge Nib Below Fr Sp Cap Order Run.
destruct(YEl en bs pl rows n bo arr tx log builder msg fence first child floor a b Tables Rows(proj1 Links)(proj2 Links))as(hp&Ptr&Al&Fit&Reb).
pose proof Tables as(h&old&fresh&warm&H&_&_&Bs&Tx&Fence&Msg&Top&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Yxd input ctxt initial k en last lower bs hp nib rv D Site U P Time Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next&Stop&Align&Span&Block&Ts&Dom&Byte&Cells).
pose proof(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Ts Dom Byte Cells)as Rt.
assert(High:forall addr,w2n child<=w2n addr ->memory last addr=memory en addr).
{ intros addr Bound;pose proof(proj1 Fr)as Low.
exact(Ye0Z input ctxt initial k en last rv nib addr hp sp lower D Site ltac:(lia)Ptr Fit Sp ltac:(lia)U P Time Nib ltac:(change(w2n Yz)with scratchStart in Fit;lia)Run). }
assert(C:forall f,f<=176 ->Yaa(memory last)child f=Yaa(memory en)child f).
{ intros f Fld;unfold Yaa;f_equal;apply High;rewrite Yq by lia;lia. }
assert(MsgCell:forall f,f<=160 ->Yaa(memory last)msg f=Yaa(memory en)msg f).
{ intros f Fld;unfold Yaa;f_equal;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof Reb as(Pa&Pb&Wa&Wb&Ra&Rb&Apart).
assert(Keep:forall r,w2n bs<=w2n(Yx r) ->YaP en hp r ->YaP last hp r).
{ intros r Low R;apply(Yep en last hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros p size addr Seg(Lo&Hi).
pose proof(YedA en hp r p size R Seg).
pose proof(YcA en hp _ _ _ _ Rep Base Wide p size Seg)as(_&_&End).
apply Cells;lia. }
split;[exact Rt|split].
- unfold Ybg in*;rewrite !C,!MsgCell by lia;exact Links.
- exists hp,a,b;split;[exact Room|]. unfold YeT;rewrite !C by lia.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Keep a ltac:(rewrite Pa;apply Order;auto)Ra)(conj(Keep b ltac:(rewrite Pb;apply Order;auto)Rb)Apart)))))).
Qed.
End QbZR.

Module QbZS.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QjI QT QU QZ QaH QQ QbZP Qoh Qbj QaI Qaq Qas Qnw Qad Qa5 Qbp QeP Qcp Qae.

Import QVm Qnx.
Open Scope N_scope.

Theorem YgVa {F}(s t:state 64 F)hp stop base off bytes key:
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->Yj t base off=Yj s base off ->
(forall row,Yan s base off(Yx row) ->YaP s hp row ->
forall b len a,YZ row b len ->YB b len a ->memory t a=memory s a) ->
Ye2 s base off bytes key ->Ye2 t base off bytes key.
Proof.
intros Ptr Next Grow Domain Byte Field Keep(h&row&H&Slot&Ready&Size&Query).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
specialize(Keep row Slot Ready).
exists stop,row;split;[exact Next|split;[split|]].
- rewrite Domain;exact(proj1 Slot).
- rewrite Field;exact(proj2 Slot).
- split.
+exact(Yqr t hp stop row Grow
(Yep s t hp row Ready Domain Byte Keep)).
+exact(conj Size(Yf2i hp stop row key Query Grow)).
Qed.



Theorem YgVb {F}(s t:state 64 F)hp selected set_key value ret
base record_bytes off bytes key:
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Ybe s hp selected ->mapped s ->
Ya s(strlit "t")(Yx selected) ->Ya s(strlit "key")set_key ->
Ya s(strlit "value")value ->
88<=w2n base ->24<=record_bytes ->w2n base+record_bytes<=w2n hp ->off+8<=record_bytes ->
Yav(fun b len=>b=base/\len=record_bytes)selected ->
(forall peer,Yan s base off(Yx peer) ->YaP s hp peer ->
Yav(YZ peer)selected) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ye2 s base off bytes key ->Ye2 t base off bytes key.
Proof.
intros Ptr Align Limit Ready Map T K V Low Size Bound Off RecordApart Peers Run Query.
destruct(YoS s t hp ret Map Ptr Align Limit Run)as(_&stop&Next&_&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(Ykj s t hp selected set_key value ret Ready Ptr Limit Map T K V Run)as Frame.
refine(YgVa s t hp stop base off bytes key Ptr Next(proj1 Span)Domain Byte _ _ Query).
- unfold Yj;apply(Frame base record_bytes _ Low Size Bound
((proj1(Yfg _ _))RecordApart base record_bytes(conj eq_refl eq_refl))).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros peer Slot Row b len a Segment Cell.
destruct(proj1 Row)as(Floor&Width&Stride&Contents).
destruct(YcA s hp _ _ _ _ Contents Floor Stride b len Segment)
as(PeerLow&PeerSize&PeerTop).
exact(Frame b len a PeerLow PeerSize PeerTop
((proj1(Yfg _ _))(Peers peer Slot Row)b len Segment)Cell).
Qed.
End QbZS.

Module QbZT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgr Qac QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qae.

Open Scope N_scope.

Import Qno QOs QgD Qaij QSK.



Import Qb9 Qnx QbZS.
Theorem YgVc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ye2 s bs 72 20 addr ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ye2 t bs 72 20 addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(Low&Len&Top).
apply(YgVb s t hp r key value ret bs 80 72 20 addr H Al Lim Ready M T K V Low Len Top ltac:(lia));[| |exact Run|exact Idx].
- intros b len b' len' [-> ->]Seg;exact(Away bs 80 b' len' O Seg).
- intros q Slot Row.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx(old++pre))(map Yx(post++warm))(Yx r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
Theorem YgVd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ye2 s bs 72 20 key ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->Ye2 t bs 72 20 key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(YnC fin t _ _ _ _ Exit).
exact(YgVc en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YnC s en _ _ _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QbZT.

Module QbZU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qar Qeb QaB Qcw QT QU QQ QnT QMe Qab Qgr QJ Qac QaI QN QaQ Qae QaW QaA Qbj Qa1 Qnx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Import Q7R QkB QhE Qb8 QajC QwC Qgr Qap QaR Qbz.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas.
Local Opaque guestAst.
Import QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT.
Definition YgVe {F}(s:state 64 F)bs key:=
((YcG s bs/\w2n Yz<=w2n key/\w2n key+20<=dimword 64) \/YXn s bs key) \/Ye2 s bs 72 20 key.
Theorem YgVf input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first child key sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
YH child ->Yg9M bs pl rows n bo arr tx log builder msg fence first child s ->
Yg9P tx s key ->Ya s(strlit "addr")key ->YgVe s bs key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
Yf3V t child/\YCG t child.
Proof.
intros D start Site U P Lower Fr Tables Phase Key Query Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>YgVe u bs key/\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
apply(Yg9O bs pl rows n bo arr tx log builder msg fence first child t).
apply(Yg9R bs pl rows n bo arr tx log builder msg fence first child Q s t key ret).
- intros u v Frame[Qu Su];split.
+destruct Qu as[[(I&Low&End)|Heap]|Repeat];[left;left;exact(conj(Ynh u v bs Frame I)(conj Low End))|left;right;exact(YDD u v bs key Frame Heap)|right;exact(YnC u v bs 72 20 key Frame Repeat)].
+change(FLOOKUP(globals(Yl v))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Frame;exact Su.
- intros u v Mu(R&_)Ku Mark[Qu Su];split.
+destruct Qu as[[(I&Low&End)|Heap]|Repeat].
*left;left;split;[|exact(conj Low End)]. exact(Y6q u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R I(or_introl eq_refl)Mu Ku Mark).
*left;right;exact(YdcM u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Heap(or_introl eq_refl)Mu Ku Mark).
*right;exact(YgVd u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Repeat(or_introl eq_refl)Mu Ku Mark).
+rewrite(Yddh u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)Mu Ku Mark);[exact Su|unfold YwR;cbn[List.map List.In];tauto].
- exact(conj Query Sp).
- exact Fr.
- exact Ms.
- exact Tables.
- exact Phase.
- exact Key.
- intros block last v At[Qb Sb]K R Body.
apply(YgVY bs pl rows n bo arr tx log builder msg fence first child block last key v
Fr(path_mapped _ _ _ _ Ms At)R K Qb);[|exact Body].
intros en fin Visit K' Keep R' Read;pose proof(Yn _ _ _ _ _ _ At Visit)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
destruct(Ye0R input ctxt initial k en after_block_read en D Root(reached_root _ _))as(owner&nib&B&Nib&Below&Sponge).
pose proof R' as(Tables' &Links' &Warm').
pose proof Tables' as(_&_&_&_&_&_&_&_&_&_&_&_&Bg&_);rewrite Bg in B;injection B as<-.
assert(Order:forall off,off=168 \/off=176 ->w2n bs<=w2n(Yaa(memory en)child off)).
{ intros off O;pose proof(YfwH en bs pl rows n bo arr tx log builder msg fence first child Tables' Links' off O);lia. }
pose proof(YaO _ _ _ _ Hit)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
exact(YgVZ input ctxt initial k en fin v lower bs pl rows n bo arr tx log builder msg fence first child nib sp D
Root U P ltac:(lia)R' Sponge Nib Below Fr(eq_trans Keep Sb)Cap Order Read).
- exact Run.
Qed.
End QbZU.

Module QbZV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qar Qeb QaB Qcw QT QU QQ QnT QMe Qab Qgr QJ Qac QaI QN QaQ Qae QaW QaA Qbj Qa1 QbZP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Import Q7R QkB QhE Qb8 QajC QwC Qgr Qap QaR Qbz.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas.
Local Opaque guestAst.
Import QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QbZU.
Import finite_map.
Import Q5u QbL9 QjB QOt QDO Qr7 QY Qak Qcx QaF.
Import alignment.
Import Qnx Qb9 Qas Qaq Qbt Qac QM8 QaQ QU Qbb QaH Qcp Qbd Qad Qg6.
Lemma YgVg {F}(s:state 64 F)hp owns members specs items base spec key b len:
YcY s hp owns members ->
(forall r,List.In r items ->List.In r members) ->
List.Forall2(YaR s base)specs items ->List.In spec specs ->
owns b len ->w2n b<=w2n key ->w2n key+24<=w2n b+len ->w2n b+len<=w2n hp ->aligned 3 key ->
(exists h item,Yo s h/\Yan s base(record_offset spec)(Yx item) /\YaP s h item/\Yau item=20) ->
Yo s hp ->Ye2 s base(record_offset spec)20 key.
Proof.
intros Group Members Bind Member Own Lo Hi End Al(h&r&H&Slot&R&Bytes)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Ybl s base specs items spec Bind Member)as(pre&actual&post&Ord& (Field&_)).
assert(I:List.In actual members)by(apply Members;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Apart).
assert(Eq:r=actual)by(apply(Ya7 s hp hp r actual(proj1 R)Ready);pose proof(proj2 Slot)as A;pose proof(proj2 Field)as B;rewrite A in B;now injection B).
subst actual;apply(Yg9L s base(record_offset spec)20 key hp r Ptr Slot R Bytes Al ltac:(lia)ltac:(lia)).
intros q sz c n[-> ->]Seg;specialize(Apart b len c n Own Seg);unfold YU in*;lia.
Qed.
End QbZV.

Module QbZW.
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
Import QbZV Qnx QaR QeI QaW QaQ Qbd QbQj QbZU Qbb.
Open Scope N_scope.

 
Theorem YT4 {F}(s:state 64 F)bs tx msg fence first ca:
(exists owns,Y7 s bs tx msg fence first owns/\owns ca 24) ->
aligned 3 ca ->YbW s bs tx ->
Ye2 s tx 8 20 ca/\Ye2 s bs 72 20 ca.
Proof.
intros(owns& (hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&B&T&_&Group&_&Bounds) &Own)Al(Acc&Block).
destruct(Bounds ca 24 Own)as(_&_&End).
split.
- refine(YgVg s hp _ _ tx_rows fresh tx(Build_record_table 8 20 24 32)ca ca 24 Group _ T
(or_introl eq_refl)Own(N.le_refl _) (N.le_refl _)End Al Acc Ptr).
intros r I;apply in_or_app;left;apply in_or_app;auto.
- refine(YgVg s hp _ _ _ old bs YaF ca ca 24 Group _ B _
Own(N.le_refl _) (N.le_refl _)End Al Block Ptr).
+intros r I;apply in_or_app;left;apply in_or_app;auto.
+apply in_or_app;right;now left.
Qed.
End QbZW.

Module Qhh.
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
Import QkP QbZW Qb6 QY QrX Qm5 Q1O QeI Qb9 QVm Qnx QaI QaR Qas QaQ Qad Qbt QaW.
Open Scope N_scope.



 
Definition Ycb {F}(x:state 64 F)bs tx msg fence first ca:Prop:=
aligned 3 ca/\w2n msg+176<=w2n ca/\
exists owns,Y7 x bs tx msg fence first owns/\owns ca 24.

Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>Ycb z bs tx msg fence first ca).

Lemma YgVh pl rows n bo arr log builder:
Yam x bs pl rows n bo arr tx log builder msg fence first ->
Yo x ca ->aligned 3 ca ->
(exists owns,Y7 y bs tx msg fence first owns/\owns ca 24) ->
Key y.
Proof.
intros(hp&_&_&_&Hp&_&_&_&_&_&Mf&Fh&_)Ptr Al R.
pose proof(Yc0 x ca hp Ptr Hp)as Eq;subst hp;split;[exact Al|split;[lia|exact R]].
Qed.

Lemma YRA:YeP x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al&Low&owns&R&Own);destruct(Pass owns R)as(more&T&Grow).
split;[exact Al|split;[exact Low|exists more;exact(conj T(Grow ca 24 Own))]].
Qed.

Lemma Yb9:Yb6 x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al&Low&owns&R&Own);split;[exact Al|split;[exact Low|exists owns;auto]].
Qed.

Lemma YgVi:Key x ->~YcL bs ca.
Proof.
intros(_&Low&owns& (hp&_&_&_&_&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&_&_&_&Bounds) &Own).
destruct(Bounds ca 24 Own)as(_&_&End);intros[A|[A _]];lia.
Qed.

Lemma Yk3:Key x ->YbW x bs tx ->
Ye2 x tx 8 20 ca/\Ye2 x bs 72 20 ca.
Proof. intros(Al&_&R)Ix;exact(YT4 x bs tx msg fence first ca R Al Ix). Qed.

 
Lemma YgVj spec hp row:
Key x ->List.In spec tx_rows ->record_key_size spec=20 ->
Yj x tx(record_offset spec)=panSem.Word(Yx row) ->
Yo x hp ->Ybe x hp row ->YII hp row ca.
Proof.
intros(Al&_&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&T&_&Group&_&Bounds) &Own)
Member Size Slot H Ready.
pose proof(Yc0 x hp top H Ptr)as Eq;subst top.
destruct(Ybl x tx tx_rows fresh spec T Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Ya7 x hp hp row actual Ready R);
pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
refine(YeeG hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End Qhh.

Module QbZX.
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
Import QaA QaB QbTF QbZK QbTH QbZM QbTC QbTJ QbZN QbTZ QbTY QbTU QbTD QeE Qar QY Qah QU QK4 QMz QrP Qap Qa9 QaC QQ Qcg QbL Qb9 QaI QN Qas QD0 QC6 QaQ Qad Qbt QaW Qcp Qae Qhh Qawr.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import panProps.
Import Parameters.
Lemma YgVk {F}(s:state 64 F)bs tx msg fence first hp outer target:
Ycb s bs tx msg fence first target ->Yj s tx 32=Word(Yx outer) ->
Yo s hp ->YaP s hp outer ->YLR s hp outer target.
Proof.
intros Key Slot H Row;right.
exact(YgVj s bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer
Key ltac:(cbn[tx_rows List.In];tauto)eq_refl Slot H(proj1 Row)).
Qed.

Theorem YgVl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YFE s tx prior log kb address lo items hp outer registry count ->
w2n log+YJ<=w2n tx ->Ycb s bs tx msg fence first target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
YEL s ->YH ev ->Ya3 s ev rec ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->Ya3 t ev rec/\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YJ<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YSd outer active).
assert(Group:YcY s hp owns(outer::(items++rest))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrK _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))]. }
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Ypo,s)=(None,u))in Sel.
destruct(YgJ6 s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro
(YgVk s bs tx msg fence first hp outer target Low(proj2 Slot)H Ro)
Table Addr Group Diff Bounds Log Sel)
as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y46 k ->keeps_key k Ydj Ypo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
split.
2:{ intros watch High.
rewrite<-(YgVR s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgVQ u t h log src kb ret(YQ _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YgJ1 u t h log src kb ret ev rec(YQ _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr
(YgJ4 s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[YDk evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcX _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yx r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yx r))s)in*.
assert(T:Ya u(strlit "inner")(Yx r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YgVQ u t hp log r kb ret M H Fit(Yh3 s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YgJ1 u t hp log r kb ret ev rec M H Fit(Yh3 s u hp r eq_refl Tr)Far Room Fr(Yqi s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QbZX.

Module QbZY.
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
Import QaA QIF QbTM QbTT QbZN QbTZ QbTY QbTU Qcv QY QU QK4 QMz QFX QrP QZ QaC Qawx QQ Qb9 QajC QaI QN Qaq Qas QD0 Qb8w QaQ Qad Qbt QlF QaW QeP Qae Qhh QbZX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgVm {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YFE s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
Ygd t/\Yfu s t tx msg.
Proof.
intros M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_&G&ND&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:forall stop,Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
(forall b len a,owns b len ->YU b len log YJ ->YB b len a ->
memory t a=memory s a) ->
(forall q b len a,List.In q active ->Yx q<>Yx outer ->
YZ q b len ->YB b len a ->memory t a=memory s a) ->
Ygd t/\Yfu s t tx msg).
{ intros stop Pt Align Grow Keep Peer.
split;[exists stop;refine(conj Pt(conj _(conj(proj2 Grow)Align)));lia|].
split.
- unfold Yj;apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Pass:forall spec,call_mark spec ->YfW s tx spec ->YfW t tx spec).
{ intros spec Kind(h&r&Ph&ReadSlot&Tr).
unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
exists stop,r;split;[exact Pt|split].
+assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;rewrite(Keep tx 72);[exact ReadSlot|left;right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(YWL t hp stop r);[|lia].
refine(Yep s t hp r Tr D B _).
intros b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q active)by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite ReadSlot in Read;injection Read as Same.
pose proof(Ya7 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as IdR;subst r.
refine(Peer q b len a I _ Seg Cell).
unfold active in ND;rewrite map_app in ND;pose proof(proj1(YOz _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yf56 s tx _ _ Tx(proj2(YOz _ _ Dist))spec(Build_record_table 32 20 24 8)_ _
Member ltac:(cbn[tx_rows List.In];tauto)ltac:(destruct Kind as[->| ->];cbn;discriminate) (proj1 Binding)Slot). }
intros(A&C);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)C)). }
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YSd outer active).
assert(Group:YcY s hp owns(outer::(items++rest))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrK _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))]. }
assert(Width:Yau outer=20).
{ destruct(Ybl _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya7 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+destruct(YgJN s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro(YgVk s bs tx msg fence first hp outer target Created(proj2 Slot)H Ro)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrK;auto.
+destruct(YgJN s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro(YgJT s tx hp log kb outer registry target Live Early)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrK;auto.
+destruct(YgVV s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)
as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrK;auto.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya7 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSd r items).
assert(Group:YcY s hp owns(r::(rest++active))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrK _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLB s hp kb r Al Tr Earlier)as Q.
destruct(YgJ9 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop&row&Pt&Aln&Grow&Id&_&_&Gt&Keep&Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End QbZY.

Module QbZZ.
Import QcB QdE.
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
Import QbXc QIF QbTg QbMb QvS Qqp QbZY QbZG QbTU QDI QbTD Qar Qcv QT QU Qan QrP Qcs QaC QOd QQ QbT QsN QnT Q47 Qab Qai QJ QeI Qac Qte Qaa Qaij QaI QaR QMy QN Qas QG QD0 QaQ Qee Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgVn input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
account_key_phase true s tx target ->YeS s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(YEL s ->YEL en) /\Yfu s en tx msg/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFE en tx prior log kb address lo items hp outer registry count/\
evaluate(Yqp,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgIx s t target kb ret M Addr Key Run)
as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJh input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yfu s after tx msg).
{ refine(YgB s account after tx msg(Ygy s account tx msg Entry)_).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Visit.
refine(proj2(YgRm bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first body s M _
account after target v At(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Read)).
intros x y rv AtW Rm Wit.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(Yxd input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgRj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x y hp Rm
(YU7 input ctxt s0 k x y lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first nib rv
D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJO head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YgB s after x tx msg Save(Ygy after x tx msg E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem YgVo {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->YbW s bs tx ->w2n addr+27<=w2n bs+80 ->
account_key_phase true s tx addr/\YeS s bs addr.
Proof.
intros R Floor Ix Early.
pose proof Ix as((hp&r&H&Slot&Row&Size) & (top&q&P&Cell&Tr&Width)).
pose proof R as(_&_&_&_&_&_&_&Order&_).
split;[right|exact(YgVL s bs pl rows n bo arr tx log builder msg fence first addr R(proj2 Ix) (or_introl Early))].
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor(Build_record_table 8 20 24 32)(Yx r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold YdcD,Y69,YdCm;left;rewrite Size;lia.
Qed.

Theorem YgVp input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbW y bs tx ->(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
w2n tx+72<=w2n address ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu y z tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound.
assert(Keys:account_key_phase true y tx target/\YeS y bs target).
{ destruct Position as[Early|High].
- exact(YgVo y bs pl rows n bo arr tx log builder msg fence first target
(Yp3 y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)High)|exact(conj(proj2 Iy)High)]. }
destruct Keys as(Phase&Block).
destruct(YgVn input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(YgVm en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia)After A K T ltac:(right;destruct Position;[left;lia|now right])Update)as(Hf&Post).
split;[apply(Yb28 fin z);[now rewrite(f_equal(@globals 64 _)Frame:globals z=globals fin)|exact Hf]|].
exact(YgB y en z tx msg Save(YgB en fin z tx msg Post(Ygy fin z tx msg Frame))).
Qed.
End QbZZ.

Module QbZa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbK QT QU QQ4 Qdo QQ Qaw QJ8 QN QaZ Qay QiS.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import QbHY QbU6 QbU8 QJ.
Import ListNotations.

Definition YgVq:=YfhL++List.map strlit["st_be32";"st_be64";"htab_has";"jset";"htab_new";"get_pre_state_account_optional";"get_account_optional"]++YVk.
Definition write_calls:=Eval vm_compute in fold_left Yqa YgVq storage_seed.
Lemma YgKw:forallb write_calls YVk=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgVr {F}(x z:state 64 F)sp f args body ls rt v:
mapped x ->List.In f YVk ->YlB sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YlB sp(globals z).
Proof.
intros M I0 Ptr(vs&_&Lk&_)Run.
rewrite(proj1 M)in Lk.
pose proof(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)YgVq storage_seed(YfhK sp))as Env.
exact(Env f(proj1(forallb_forall _ _)YgKw f I0)vs body ls rt Lk(dec_clock x)z v M Ptr Run).
Qed.
End QbZa.

Module QbZb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbU6 QbU8 QbUb QbYu QbUc Qiz QT Qap QaG QbU QaU Qbq QpP QQ QbT Qab QdW Qcg Qao QJ Qac Qag QhT QN Qa2 QbU7 QbZa QJ8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YgVs {F}(h x z:state 64 F)ev q r watch:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->
YMN q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaW r ->YKi ev watch ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf5 _ NoCalls q Read x z r(Yc2 _ _ _ _ C At)Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Yvn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
apply Away;destruct In as[<-|[]];cbn;auto 8.
Qed.

Theorem YgVt {F}(h t:state 64 F)ev rec r lower watch sp:
YlB sp(globals h) ->
mapped h ->YH ev ->YKi ev watch ->
(forall site f args x body ls rt v z,List.In f YVk ->
lreach opcode h site x ->YN site f args ->Ya3 x ev rec ->YlB sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya3 z ev rec/\memory z watch=memory x watch) ->
Ya3 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya3 t ev rec/\memory t watch=memory h watch.
Proof.
intros Ptr M Fr Away Write Init Run Good Time.
set(P:=fun x:state 64 F=>YlB sp(globals x) /\Ya3 x ev rec/\memory x watch=memory h watch).
enough(P t)by exact(proj2 H).
refine(YEc opcode h P YMN YgKI M _ _ _ YgKJ r t(conj Ptr(conj Init eq_refl))Run _).
- intros x y Mx Eq D B(Sx&St&Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YhZ x y ev rec Eq St)|now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx&Px&Old)Body Flow.
split;[rewrite(proj1(YgKK h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YgL3 h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|rewrite<-Old].
exact(YgVs h x z ev q o watch(proj1 M)(proj1 Px)Fr Check L Body Flow Away).
- intros site f args Check Here x body ls rt o z L(Sx&Px&Old)En Body Flow.
unfold P;rewrite<-Old.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgKI in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YhZ x z ev rec Eq Px)|now rewrite(f_equal fst Eq:memory z=memory x)].
+split;[rewrite(proj1(Y36 x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(YgUs x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow watch Away)].
exact(YgL2 x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgKL f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YgVr x z sp f args body ls rt v Mx W Sx En Body)|].
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End QbZb.

Module QbZc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbUb QbYu QbUd QbZb QbHk QY QT Qvz QZ Qap Qh3 QaU QQ Qbc Qcg Qao QJ QN Qa2 Qaz Qby QJ8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).


Theorem YgVu {F}(h t:state 64 F)ev rec r lower kb bs watch sp:
YlB sp(globals h) ->
YKi ev watch ->scratchStart<=w2n watch ->
mapped h ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,List.In f YgL5 ->
lreach opcode h site x ->YN site f args ->Ya3 x ev rec ->YlB sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya3 z ev rec/\memory z watch=memory x watch) ->
Ya3 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya3 t ev rec/\memory t watch=memory h watch.
Proof.
intros Ptr Away High M Fr Key Fit Room Sk Write Init Run Good Time.
refine(YgVt h t ev rec r lower watch sp Ptr M Fr Away _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) \/Ya3 z ev rec/\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(YwS guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(YgL1 x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QbZc.

Module QbZd.
Import Qb9D QcB QdE.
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
Import QbU5 Qjg QIF QbMc QhF QbZ3 QbZ2 QOu QbMb QvS Qqp QbN0 QbNV QbZE QbZG QbTn QbU8 QbTo QbZH QbZF QbTr QDI QbNA Qtz QbUY Qar QY QT Qce Qan QrP Qap QaC QAA QdH QQ Qa8 QsN Qab Qai Qao QJ Qcd QeI Qaa QN Qa2 QG Qaz Qby Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgVv input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
Yga h tx ->
G h ->R h items ->
YbW h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->G x0/\R x0 items/\YbW x0 bs tx/\Yfu h x0 tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u/\R u items/\YbW u bs tx/\Yfu h u tx msg).

pose(RM:=YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgKy h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(Ygy h h tx msg eq_refl))))Run Time At0 Here0).
- intros x y Eq(Gx&Rx&Ix&Cx).
exact(conj(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(YdM x y bs tx Eq Ix)(YgB h x y tx msg Cx(Ygy x y tx msg Eq))))).
- intros x y Mx Op(Gx&Rx&Ix&Cx).
pose proof(YNf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy;split;[exact Gy|].
split;[exact(YyO x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+exact(YgKH x y bs pl rows n bo arr tx log builder msg fence first kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dm B(or_introl W)).
+pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(YgB h x y tx msg Cx(YgOU x y bs pl rows n bo arr tx log builder msg fence first hp
(RM x Gx)(RM y Gy)H Dm B _)).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z Split At Here(Gx&Rx&Ix&Cx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbW x bs tx ->YbW z bs tx) ->Yfu h z tx msg ->Inv z)
by(intros((A&B) &F)C;exact(conj A(conj B(conj(F Ix)C)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
refine(YgKH x z bs pl rows n bo arr tx log builder msg fence first kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
refine(YgB h x z tx msg Cx _).
pose proof(RM x Gx)as(cursor&_&_&_&H&_&Lim0&_).
destruct Eff as[S|[W|W]].
+apply(YgOU x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros ptr A B;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
+apply(YgOU x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros;apply W;right;lia.
+exact(YgV7 x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
+apply Keep.
*destruct(proj2(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(conj Post Iwarm).
*exact(proj1(proj2(YgVJ h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))x site args p ls rt v z At Here En Body).
+apply Keep.
*exact(YgVN input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAA pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(YgVK input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+destruct(YgVM input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj A(conj B(conj Iz Cz))).
Qed.
End QbZd.

Module QbZe.
Import Qb9D QlK QcB QdE.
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
Import QXd QbU9 QGb Qjg QIF QhF QbZI QbZ2 QbZJ QDf QbMb Qw3 QbTC QbYz QvS Qqp QbZO QbZZ QbNV QbTk QbTl QbYu QbZH QbTr QbUU QbTU QbTs QbNE QbZc QbZd QDI QbNA QbEh Qtz QbTD Qiz Qar QY QT Qah QU QT7 QeZ Qd3 FirstDirectRows QRu Qvz QayS QayR Qan QrP QaJ Qap QaF QwN Qh3 QaC Qawt QaU QdH QQ Qbm QsN QnT Q47 Qab Qai QaE Qcg Qaf Qc1 QJ QaV Qcd QeI Qac Qag Qiu Qaa Q8O QN QGL Qa2 QG Qat Qaz Qby Qgy Qd0 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Lemma sstore_route:exists n,Ygc(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YgVw {F} main(start a out:state 64 F)ev rec watch:
reached main start YA a ->
eval a Yaq=Some(ValWord(n2w 85)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->YeC ev rec watch ->
(forall h y r,reached main start(Yh guestFn_op_sstore)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
Ya3 y ev rec/\memory y watch=memory h watch) ->
evaluate(YA,a)=(None,out) ->YF out ev/\memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=Ya0 a(n2w 85)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->
Ya3 x ev rec/\memory x watch=memory a watch ->
Ya3 y ev rec/\memory y watch=memory a watch).
{ intros x y SF(St&Mem);split;[exact(YhZ x y ev rec(f_equal(@Yy _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->
Ya3 z ev rec/\memory z watch=memory a watch).
2:{ destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as((V&_) &Equal);exact(conj V Equal).
- destruct(Transfer z _ Run eq_refl)as((Ev&Cur&Empty&_) &Az).
pose proof(YQ _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnI entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Act)as(Keys&Keep2).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.

Theorem YgVx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Yga s tx ->YbW s bs tx ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
Yq4 ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->Ya9 start ws ->w2n pl+64<=w2n ws ->Ycd s ws bs ->Ykl pl bs msg cache ->
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
YKi ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->YeC ev rec watch ->
YF t ev/\memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb0)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YgVw main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ywj s h ev rec Data Live)as Stack.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Ykc input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yee=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
YbW x bs tx ->account_key_phase true x tx target/\YeS x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgVo x bs pl rows n bo arr tx log builder msg fence first target
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdM s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgVu h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgK1 h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_&_&c&d&Tables).
split;[exact(Yfyk x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YgK2 h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVj h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgIv input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(Yqi x c ev rec eq_refl Px)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yif x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgV2 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yif x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbW x bs tx).
{ destruct(YMM h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKN h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoM u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdM s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdM end0 x bs tx Close).
exact(proj2(YgVN input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YAA pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgVO input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yom s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YgVv input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(Yom s h ws bs Eq Placed)Loc(proj2(Ygy s h tx msg Eq)Marks)Gh Rh
(YdM s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YRV h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\YeS c bs target).
{ pose proof(YdM x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgVo c bs pl rows n bo arr tx log builder msg fence first target
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgVP input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCV c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgJO h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgVW en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T
(WidthLookup(WidthQuery(YgIw x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)))Fr
(Yqi mid en ev rec Frame(KeepQuery ev rec Fr(Yqi x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(Yqi fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End QbZe.

Module QbZf.
Import Qb9D QcB QdE.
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
Import QbU9 Qjg QIF QhF QbXT QbZ2 QbMb QvS Qqp QbZZ QbNV QbTk QbZE QbZG QbTl QbU8 QbZH QbZF QbTr QbUU QbZd QDI QbNA Qtz Qiz Qar Qcv QY QT Qan QrP Qap Qcs QaC QaU QdH QQ Qa8 QsN Qab Qai QJ Qcd QeI Qac Qaa QN Qa2 QG Qaz Qby Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgVy input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
Yga h tx ->
G h ->R h items ->
YbW h bs tx ->w2n tx+72<=w2n address ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ygd t/\Yfu h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Range:forall y,G y ->Ygd y).
{ intros y Gy;pose proof(RM y Gy)as(hp&_&_&_&H&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
exists hp;split;[exact H|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
pose proof(proj2(YgVJ h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))as(Warm&Prefix).
refine(YgKM h t ev(fun u=>Ygd u/\Yfu h u tx msg)r lower M Ev Fr _ _
(conj(Range h Gh)(Ygy h h tx msg eq_refl))Run Good Time).
- intros x y Mx(Gl&Dom&Byte&W) (Hx&Cx).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
split;[apply(Yb28 x y);[now rewrite Gl|exact Hx]|].
exact(YgB h x y tx msg Cx(YgRM x y tx msg ltac:(lia)ltac:(lia)Hx Dom Byte
ltac:(now rewrite Gl)W)).
- intros site f args x p ls rt v z In At Here(Hx&Cx)En Body Bound.
cbn[YVk List.map List.In]in In.
assert(Split:(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage")by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto 8).
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+destruct(Prefix x site f args p ls rt v z At Here Allowed En Body)as(Post&Gl).
split;[apply(Yb28 x z);[now rewrite Gl|exact Hx]|exact Post].
+split.
*destruct(proj2(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(Range z(proj1 Post)).
*exact(Warm x site args p ls rt v z At Here En Body).
+split.
*apply(Range z);exact(proj1(proj1(YgVN input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAA pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound))).
*exact(YgVK input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+assert(Ix:YbW x bs tx).
{ destruct(YMM h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKN head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache YoM u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdM end0 x bs tx Close).
exact(proj2(YgVN input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAA pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(YgVM input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj(Range z A)Cz).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YRV h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgVv input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as(Gx&R0&Ix&_).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCV y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdM x y bs tx eq_refl Ix)as Iy.
pose proof(YgVp input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr KeyArg Older Body Bound)as Post.
exact(conj(proj1 Post)(YgB h x z tx msg Cx(YgB x y z tx msg(Ygy x y tx msg eq_refl)(proj2 Post)))).
Qed.
End QbZf.

Module QbZg.
Import QlK QcB QdE.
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
Import Qjl QGb QIF QbZ2 QDf Qw3 QbVz QvS Qqp QbXU QbZf QDI Qx2 Qtz Qar QY QT Qah QT7 Qfb QRu QayS QayR Qan QaJ Qap QwN QaC QgL Qawt QdH QQ Q47 Qab Qai Qaf Qc1 QJ QaV QeI Qag Qaa Q8O QN Qa2 QG Qaz Qby Qd0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YgVz input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Yyc s ev msg bs ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Yga s tx ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
Yfu s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb0)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgV5 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)
as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(YfZ s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(YgRO main sys s t ev rec tx msg(proj1(proj1 Live))Path Fetch Ms Fr Gap
(YcD s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ywj s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yee=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ykc input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Yga h tx)by(exact(proj2(Ygy s h tx msg Eq)Marks)).
destruct(YgVy input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell
(Yif s h bs target Eq Account)Ch Sep Position PW(Yom s h ws bs Eq Placed)Location Hm
HereG
(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(YdM s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as(Range&Records).
exact(conj(YgB s h y tx msg(Ygy s h tx msg Eq)Records)Range).
Qed.
End QbZg.

Module QbZh.
Import QcB QdE.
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
Import QIF QbZe QbZ2 QDf QbVz QvS QbZg Qx2 Qtz Qar QY QT QT7 Qd3 Qfb Qan QaJ QZ Qap QaF QaC QgL QdH QQ Qai QJ QN QG Qaz Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgW0 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Yyc s ev msg bs ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Yga s tx ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
Yfu s t tx msg/\YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call.
split;[exact(YgVz input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call)|].
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgV5 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)
as(cm&target&Ptr&Cell&Safe&Lookup).
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YF t ev/\memory t x=memory s x).
2:{ destruct(Watch _(or_introl eq_refl))as(A&W);exact(conj A(conj W(fun x H=>proj2(Watch x(or_intror H))))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(YcD s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(YgVx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache x D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL GapK After O BA LowF Marks
(proj2(proj2 Ix))Fr Gap Live R K Safe Ptr Cell Position Work PW Placed Location Prefix Sep Rows Gs Fetch Call _ ltac:(lia)ltac:(lia)Hd).
intros i I;apply Ne;cbn in I;lia.
Qed.
End QbZh.

Module QbZi.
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
Import QbMQ QDf QCN QbMN QbY5 Qrf QbMM QbHv QbHw QbHu QT Qah QT7 QeZ Qd3 Qfb QRu QayS QayR QaJ Qap QayU QwN Qawt QaU QtZ QgF QdH QQ Qbm Qab Qai QaE Qaf Qc1 QJ QaV Qac Qaa Q8O QN QG Qat QkM Qu5 Qgy.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Theorem YgW1 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YNU start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->
YlN ev rec watch ->w2n rec<=w2n watch ->YeC ev rec watch ->
cellP s ev rec watch(memory s watch) ->memory t watch=memory s watch.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Class High Hand Initial.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJZ input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YUK main sys s t _ _ _ sload_route Fn Path Fetch Ms Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya0 s(n2w 84)))).
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgFq start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(Yfwr input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfwW start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfij start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yfim input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcD s ev rec(proj1 Live))(YfwT input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(YcD s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfih input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
set(en:=Ya0 s(n2w 84)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec watch(memory s watch)).
{ intros z r Eval Good.
refine(YyN en z _ _ _(fun x=>cellP x ev rec watch(memory s watch))r sload_route
(Yxk _ _ Fn)eq_refl Ms(fun x y=>cellP_data x y ev rec watch(memory s watch))_ Eval Good).
intros u o B0 Flow.
refine(YgT2 h u bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o watch
Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi
_ Order Frames Live B0 Flow Class High Initial).
intros p u0 At;exact(proj2(All p u0(Yn _ _ _ _ _ _ Body At))). }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t(n2w(84))kk(proj1 Ms)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Act)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 watch Hand);exact Az.
Qed.
End QbZi.

Module QbZj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcM Qrf Qx2 Qar QY QT7 Qd5 Qac QN Qaq.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.




Lemma layout_head_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YNU start(Yl s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws&item&L&Work&_&Placed&Loc&Prefix&Gap&_)k H.
change(FLOOKUP(globals s)Yee=Some(ValWord k))in H.
rewrite Key in H;injection H as<-.
exists ws,item;split;[exact Work|split;[|]].
2: { destruct Prefix as(Live&Clear&Buf&hp&old&fresh&warm&Lay&Sep).
split;[exact(YqH s(Yl s)ws item Live eq_refl eq_refl eq_refl)|].
split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Lay as(P&Al&Lim&_).
exact(YqN s(Yl s)bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay
P Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(_&_&_&tab&_&_&_&_&Ptr&Bound&_).
destruct Prefix as((_&_&_&_&_&_& (_&Slot) &_&Span&_) &_).
unfold Yj in Slot;rewrite Slot in Ptr;injection Ptr as<-;left;lia.
- pose proof(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in*;tauto.
Qed.
End QbZj.

Module QbZk.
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
Import QIF QbXT Qcv QT QU QeZ QaJ Qap Qcs QaU QQ Qbm QaE Qcg QJ Qac Qag Qoy Qiu QN QGL Qat.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma linked_dispatch {F} main(start a out:state 64 F)ev rec op tx msg:
List.In op YAT ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
let Q:=fun y=>Yfu a y tx msg/\Ygd y/\Ya3 y ev rec in
(forall h y r,reached main start(Yh(YtW op))h ->
Yl h=Yl a ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
Q y) ->
evaluate(YA,a)=(None,out) ->Yfu a out tx msg.
Proof.
intros Byte Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I&R&St).
split;[exact(YgB a x y tx msg I(Ygy x y tx msg SF))|].
split;[apply(Yb28 x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
exact(YhZ x y ev rec(f_equal(@Yy _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz&Range&Ez&Cz&Bz&Sz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(YgB a z out tx msg Qz _).
refine(YgB z u out tx msg _(Ygy u out tx msg End)).
refine(YgRM z u tx msg Tx Msg Range D B _ _).
+apply Keys;cbn;tauto.
+intros loc Hi;apply Words;lia.
Qed.
End QbZk.

Module QbZl.
Import Qci QOJ QbZB Qzu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGb Qjg QIF QOu QbHi QbMx QbHj QbZC QbHk QbZD Qar QT Qa3 Qun Qvz QAT QZ Qap Qh3 QeA QdH QQ Qa8 QmF Qbc QsN Q47 Qab Qii Qao QJ Qac QN Qas Qa2 Qaz Qby Qee Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)).
Hypothesis Order:Yaj bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YgW2(x y:state 64 F)site f args body ls rt v:
lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YG2 f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
Cx x ->Ybz x msg ->YbY x tx ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\
Yfu x y tx msg/\Ybz y msg/\YbY y tx/\
(forall addr,YeS x bs addr ->YeS y bs addr) /\Cx y.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Fields.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YG2 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiI h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
split;[exact(eq_trans(YbG(strlit "ev")_(Ybx _ 8)_ warm_ev c y _ C Run)Ex)|].
destruct(YgVI c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx(Yit x c fl ev a' b' eq_refl Car)L Order
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm Fields Run)
as(Keep&Wy&Fy&Key&Cy).
exact(conj(YgB x c y tx msg(Ygy x c tx msg eq_refl)Keep)
(conj Wy(conj Fy(conj(fun addr K=>Key addr(Yif x c bs addr eq_refl K))Cy)))). }
assert(Foot:globals y=globals x/\
((forall u,w2n u+8<=w2n Yz ->memory y u=memory x u) \/
YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YW0 x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YwS guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw c y v(YE bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.charge_lookup)as ->.
destruct(YJV c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yz)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
exact(YgVH x y bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cache Warm Fields Gl D B W).
Qed.

Theorem YgW3(x:state 64 F)site fn args:
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Cx h ->Ybz h msg ->YbY h tx ->
lreach(Yh guestFn_op_sload)h site x ->YN site fn args ->(YG2 fn=true \/fn=strlit "get_storage") ->
Yfu h x tx msg/\Ybz x msg/\YbY x tx/\Cx x/\
(forall addr,YeS h bs addr ->YeS x bs addr).
Proof.
intros All Ch Wh Fh At Here AllowedSite.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Yfu h u tx msg/\
Ybz u msg/\YbY u tx/\Cx u/\
forall addr,YeS h bs addr ->YeS u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(YgB h u z tx msg R(Ygy u z tx msg Eq))|].
split;[change(Ybz(Yl z)msg);rewrite Eq;exact W|].
split;[change(YbY(Yl z)tx);rewrite Eq;exact Fld|].
split;[exact(YcK u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yif u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(Ygy h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
assert(Calls:YlC(Yh guestFn_op_sload)h P YG2).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Ru&Wu&Fu&Cu&K).
destruct(YgW2 u z q f argv bdy ls rt v Visit Call Allowed En Run E(All q u Visit)Cu Wu Fu)
as(Ez&Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yl z)eq_refl).
exact(conj Ez(conj(YgB h u z tx msg Ru Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))). }
assert(End:P(Yl x)).
{ destruct AllowedSite as[AllowedSite| ->].
2:{ exact(proj1(YfyB h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Calls At Here)). }
set(cut:=fun p=>forallb(fun q=>negb(Y1a fn q))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut YG2(Yh guestFn_op_sload)=true).
{ unfold cut;apply existsb_exists in AllowedSite as(g&In&E);apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
destruct(YgVG(Yh guestFn_op_sload)h P(proj1 M)
cut YG2 Calls Test(Move h(Yl h)eq_refl Initial)site x At)
as[End|(p&y&Hit&Tail)];[exact End|exfalso;exact(YmZ _ _ _ _ _ _ Hit Tail Here)]. }
destruct(Move(Yl x)x eq_refl End)as(_&Rx&Wx&Fx&Cache&Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cache Kx)))).
Qed.
End Prelude.
End QbZl.

Module QbZm.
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
Import Qeo Qbg QGb Qjg QIF QbXT QbZ8 QbZ2 QbWQ Qxf QDf QbMw QbMx QbZl QbHo QbN9 QbZC QbHk Qtz Qiz Qcv QY QT Qau Qan Qap Qcs QfQ QaU QeA QdH QQ QbT Qa8 QmF QCY Qe8 QsN Q47 Qab Qai QdW Qcg Qao QJ Qcd Qag Qaa QN Qas Qa2 QG QEo Qaz Qby Qee Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgW4 input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->
(forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Qas.Yav(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->
Ybz h msg ->YbY h tx ->Yga h tx ->
w2n rec+104<=w2n ev ->Yh4 h ev rec ->
YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yfu h t tx msg/\Ygd t/\Ya3 t ev rec.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache Sep Warm Fields Marks Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YfiU h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
pose proof(proj1 Links)as(hp&_&_&_&HeadHp&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
assert(Range:Ygd h).
{ exists hp;split;[exact HeadHp|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
set(Q:=fun y=>Yfu h y tx msg/\Ygd y).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Keep&Hp).
split;[refine(YgB h x y tx msg Keep _)|apply(Yb28 x y);[now rewrite(f_equal snd Eq:globals y=globals x)|exact Hp]].
split;[unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x)|exact(Y5x x y tx Eq Dom Byte)]. }
assert(Post:Q t);[|exact(conj(proj1 Post)(conj(proj2 Post)(proj1(proj1 Bank))))].
refine(Y0G(Yh guestFn_op_sload)h Q Move YMK _ M sload_checked r t
(conj(Ygy h h tx msg eq_refl)Range)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Pre&Hx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Early:YG2 f=true \/f=strlit "get_storage" ->
Yfu h x tx msg/\Ybz x msg/\YbY x tx/\
YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,YeS h bs addr ->YeS x bs addr)).
{ exact(YgW3 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args
(fun q u L=>All q u(Yac _ _ _ _ L))Cache Warm Fields Visit Here). }
split.
2:{ pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Enter))as Root.
pose proof(Qau.Yae _ _ _ D)as Base.
assert(PostHeap:Yb26 0 body(set_locals ls(dec_clock x))).
{ destruct(Yb2R _ _ _ _ _ _ _ Here En(proj1 Mx))as[SafeBody|Writer].
- exact(Yv5 QG.entry_call start 0(proj1 Map)Base(Yvo start Map Base)
(body,set_locals ls(dec_clock x))Root SafeBody).
- exact(Yb2T QG.entry_call start 0(proj1 Map)Base(Yvo start Map Base)
_ _ _ _(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit At))Writer). }
refine(PostHeap _ _ Body _(N.le_0_l _)Hx).
destruct o as[[]|];exact Logic.I||contradiction. }
refine(YgB h x z tx msg Pre _).
unfold YMK in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDi _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
exact(YgRM x z tx msg ltac:(lia)ltac:(lia)Hx Dom Byte(Keys(strlit "heap_ptr")ltac:(cbn;tauto))LowW).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[unfold Yj;now rewrite(f_equal fst Eq:memory z=memory x)|exact(Y5x x z tx Eq Dom Byte)].
- apply bool_decide_spec in Ch;subst f.
destruct(Early(or_introl eq_refl))as(_&Wx&Fx&Cx&_).
destruct(YwS guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb ltac:(lia)Visit Here En Body Flow)as(Gl&Words).
exact(proj1(YgVH x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 ltac:(lia)
Order Cx Wx Fx Gl Dom Byte(or_intror(or_introl Words)))).
- apply bool_decide_spec in Ch.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+destruct(Early(or_intror eq_refl))as(_&Wx&Fx&Cx&Keys).
pose proof(proj2(YfyB h x(fun _=>True)site args(proj1 M)Logic.I
ltac:(unfold QeA.YlC;intros;exact Logic.I)Visit Here))as Shape;subst site.
pose proof(YgV6 h x ev cm target kb M Fr Ev Kb ltac:(lia)Safe Ptr Cell Visit)as T.
destruct(YfyZ x target args body ls rt(proj1 Mx)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
refine(YgB x c z tx msg(Ygy x c tx msg eq_refl)_).
exact(YgVC input ctxt s0 k sys c z bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v
D Sys(Yn _ _ _ _ _ _ Hit Enter)U P Sponge PL Nib Work
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr
(Yif x c bs target eq_refl(Keys target Key)) (All _ _ At)Order Fx
(Y5x x c tx eq_refl eq_refl eq_refl(proj2 Pre Marks))Body ltac:(lia)).
+assert(Allowed:YG2 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Early(or_introl Allowed))as(_&Wx&Fx&Cx&_).
exact(proj1(proj2(YgW2 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x z site f args body ls rt v
Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx Fx))).
Qed.
End QbZm.

Module QbZn.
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
Import Qjl QbMQ QGb QIF QbZk QbZ2 QDf QbVz QbMN Qrf QbZj QbZm Qx2 Qtz QbMM QbHv QbHw QbHu Qar QY QT Qah QT7 Qfb QRu QayS QayR Qan QaJ Qap QwN QgL Qawt QdH QQ QmF Q47 Qab Qai Qaf Qc1 QJ QaV Qac Qag Qaa Q8O QN QG Qaz Qby Qee Qd0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YgW5 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Yyc s ev msg bs ->YbY s tx ->Ybz s msg ->Yga s tx ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->
Yfu s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb0)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
destruct Layout as(ws&cache&items&Work&_&_&_&Prefix&Sep&_).
destruct(YgV5 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)
as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(YfZ s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(linked_dispatch main sys s t ev rec 84 tx msg ltac:(cbn;auto 9)Path Fetch Ms Fr Gap
(YcD s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ywj s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yee=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(YgFq start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 ltac:(lia) (Sk _ _(reached_root _ _))Order
ltac:(rewrite Eq;exact Head))as Entry.
pose proof(Yfwr input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfwW start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfij start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yfim input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcD s ev rec(proj1 Live))(YfwT input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(YcD s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfih input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hw:Ybz h msg)by(change(Ybz(Yl h)msg);rewrite Eq;exact Warm).
assert(Hf:YbY h tx)by(change(YbY(Yl h)tx);rewrite Eq;exact Fields).
assert(Hm:Yga h tx)by(exact(proj2(Ygy s h tx msg Eq)Marks)).
destruct(YgW4 input ctxt s0 k lower sys h y bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL Sk Safe Ptr Cell
(Yif s h bs target Eq Account)Ch
ltac:(intros base len c count[A|A]Seg;apply(Sep base len c count);tauto)Hw Hf Hm Gap Stack Frames Eval Good End)
as(Records&Range&Startup).
exact(conj(YgB s h y tx msg(Ygy s h tx msg Eq)Records)(conj Range Startup)).
Qed.
End QbZn.

Module QbZo.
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
Import QIF QDf QbVz Qrf QbZi QbZj QbZn Qx2 Qtz Qar QY QT QT7 Qd3 Qfb Qan QaJ QZ Qap QaF QgL QgF QdH QQ QmF Qai QJ QN QG QkM Qee Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgW6 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Yyc s ev msg bs ->YbY s tx ->Ybz s msg ->Yga s tx ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->
Yfu s t tx msg/\YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
split;[exact(YgW5 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call)|].
pose proof(YgFr input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call)as((StackT&_) &_).
split;[exact(proj1(proj1 StackT))|].
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->memory t x=memory s x).
2:{ exact(conj(Watch _(or_introl eq_refl))(fun x H=>Watch x(or_intror H))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(YcD s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlN ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgW1 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End QbZo.

Module QbZp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QjA QbY2 QbHQ QOu Qar QU QbM QaU Qyx QQ Qab Qqn Qel QJ Qac Qag QN Qd8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma YgW7 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgSu s t ev/\Yle s t) /\(Yad s ev ->Yad t ev) \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(YgSu s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YfgB s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:YgSu s z ev).
{ refine(reader_invocation body start(fun u=>YgSu s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfgA s z t Ft Heap)]|]]].
2:{ destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yen s t ev);rewrite(f_equal(@Yy _)Ft:Yy t=Yy z).
unfold Yy;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key f es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YgW8 {F}(s t u:state 64 F)ev:
YgSu s t ev ->YgSu t u ev ->YgSu s u ev.
Proof. intros A B x H;exact(eq_trans(B x H)(A x H)). Qed.

Theorem YgW9 {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
mapped h ->Yad h ev ->Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgSu h t ev/\Yle h t) /\Yad t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(YgSu h u ev/\Yle h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgSu h t ev/\Yle h t) /\Yad t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(YgSu h u ev/\Yle h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[(Fin& (K&H) &Bt)|(u&last&c&A&M&Buf&I&K&D&C&E&Eq)].
- left;split;[exact(Yf6 h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yad(Yl y)ev);rewrite Frame;exact Bt].
split;[|exact(YfgA h x y Frame H)].
intros i Off;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:Yle h h)by(repeat split;intros;reflexivity).
assert(G0:YgSu h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YgSv _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done& (K&H) &Bt)|(u1&l1&v1&S1&M1&B1& (K1&H1) &Keep1&L1&R1&F1)];[left;exact(conj Done(conj(conj(YgW8 h h _ ev G0 K)(YMa h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(YgW8 h h u1 ev G0 K1)as G1.
pose proof(YMa h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YgSx _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (K2&H2) &Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YgW8 h u1 u2 ev G1 K2)as G2.
pose proof(YMa h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YgSv _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)
as[(Done& (K&H) &Bt)|(u3&l3&v3&S3&M3&B3& (K3&H3) &Keep3&L3&R3&F3)];[left;exact(conj Done(conj(conj(YgW8 h u2 _ ev G2 K)(YMa h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(YgW8 h u2 u3 ev G2 K3)as G3.
pose proof(YMa h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YgSv _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)
as[(Done& (K&H) &Bt)|(u4&l4&v4&S4&M4&B4& (K4&H4) &Keep4&L4&R4&F4)];[left;exact(conj Done(conj(conj(YgW8 h u3 _ ev G3 K)(YMa h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(YgW8 h u3 u4 ev G3 K4)as G4.
pose proof(YMa h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YgSv _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)
as[(Done& (K&H) &Bt)|(u5&l5&v5&S5&M5&B5& (K5&H5) &Keep5&L5&R5&F5)];[left;exact(conj Done(conj(conj(YgW8 h u4 _ ev G4 K)(YMa h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(YgW8 h u4 u5 ev G4 K5)as G5.
pose proof(YMa h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YgW7 _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)
as[(Done& (K&H) &Bt)|(u6&l6&v6&S6&M6&B6& (K6&H6) &Keep6&L6&R6&F6)];[left;exact(conj Done(conj(conj(YgW8 h u5 _ ev G5 K)(YMa h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(YgW8 h u5 u6 ev G5 K6)as G6.
pose proof(YMa h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YgW7 _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)
as[(Done& (K&H) &Bt)|(u7&l7&v7&S7&M7&B7& (K7&H7) &Keep7&L7&R7&F7)];[left;exact(conj Done(conj(conj(YgW8 h u6 _ ev G6 K)(YMa h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(YgW8 h u6 u7 ev G6 K7)as G7.
pose proof(YMa h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YgW7 _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)
as[(Done& (K&H) &Bt)|(u8&l8&v8&S8&M8&B8& (K8&H8) &Keep8&L8&R8&F8)];[left;exact(conj Done(conj(conj(YgW8 h u7 _ ev G7 K)(YMa h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(YgW8 h u7 u8 ev G7 K8)as G8.
pose proof(YMa h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YgSw _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)
as[(Done& (K&H) &Bt)|(u9&l9&v9&S9&M9&B9& (K9&H9) &Keep9&L9&R9&F9)];[left;exact(conj Done(conj(conj(YgW8 h u8 _ ev G8 K)(YMa h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(YgW8 h u8 u9 ev G8 K9)as G9.
pose proof(YMa h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YgW7 _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)
as[(Done& (K&H) &Bt)|(u10&l10&v10&S10&M10&B10& (K10&H10) &Keep10&L10&R10&F10)];[left;exact(conj Done(conj(conj(YgW8 h u9 _ ev G9 K)(YMa h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(YgW8 h u9 u10 ev G9 K10)as G10.
pose proof(YMa h u9 u10 P9 H10)as P10.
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
End QbZp.

Module QbZq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QkP QbY4 QbVy QbHP QZq QbZp QCx QIQ QbHK QbVx Qpm Qar Qe2 QY QT QU Qau QcA QZ QcH QbM Qaj Qn5 QaU QgF Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qbo Qaa Qmc QN Qas QG Qcp Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma YgWA {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "acc")c ->evaluate(YGw,s)=(None,t) ->
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgG4 en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.

Theorem YgWB input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yex ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ykx h t bs tx msg fence first ev rec addr \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ykx h u bs tx msg fence first ev rec addr/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Clear Lo Cell Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Zero:YeP h h bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof Clear as(Cls&Unt&Rx&_).
destruct(YgW9 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|split].
- exact(YUZ h h t _ _ _ _ _ H Zero).
- exact(YgSz h t ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 Done))))K). }
assert(W3:Ykx h u3 bs tx msg fence first ev rec addr).
{ split;[exact(YUZ h h u3 _ _ _ _ _ H3 Zero)|].
exact(YgSz h u3 ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 B3))))K3). }
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(watch_frame h l3 t _ _ _ _ _ _ _ _ F3
(watch_stack Ye8 h u3 l3 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Lf W3)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(watch_stack Ye8 h u3 u4 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Logic.I W3)as W4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgNg u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Reg5.
pose proof(YgWA u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as High.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[exact(Yp1 h u4 u5 _ _ _ _ _(proj1 W4)Reg5)|].
apply(YNt u4 u5 ev rec addr _ Fr Gap Rx(proj2 W4)(proj1(proj1 I5))).
intros x A;apply High;change(w2n Yz)with scratchStart;lia.
Qed.
End QbZq.

Module QbZr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QkP QbVy QD6 Qar QT QU Qb3 QbHM QbHN Qan Qaj QaC QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YgWC input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yay ex ev rec ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YeP ex ef bs tx msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(left;exact(conj High Fit)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj1(Y6y input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)
(Yer ex en ev rec eq_refl Prefix)RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:YeP ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(Yp1 ex en z _ _ _ _ _(Yuy ex ex en _ _ _ _ _ eq_refl R0)CacheZ)as PostZ.
destruct(YfgR input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yuy ex last1 ef bs tx msg fence first Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YgRJ en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(Yp1 ex en2 z2 _ _ _ _ _(Yuy ex z en2 _ _ _ _ _ eq_refl PostZ)Keep)as Cache2.
apply(Yuy ex last2 last1 bs tx msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Yuy ex u2 last2 bs tx msg fence first Final(Yuy ex z2 u2 bs tx msg fence first eq_refl Cache2)).
Qed.
End QbZr.

Module QbZs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QkP QbY4 QZq QbZq QbHV QbSD QCx QbHO QbY3 QbZr Qar QT QU Qnk Qh2 Qan QZ QbM Qaj QaC QaU QgF QQ Qa8 QbP Qab Qai QJ QaV Qac Qag Qbo Qaa QN QbGO QG Qd8 Qaz Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgWD input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yex ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ykx h t bs tx msg fence first ev rec addr \/
YzL fb h ev(strlit "warm_after_charge") /\YzL fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzO u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ykx h u bs tx msg fence first ev rec addr/\
evaluate(YzO,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Clear Lo Cell Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgWB input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ left;exact Done. }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgNj start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaO _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgWC input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After
(proj1(proj1(proj1(proj2 Ben))))RM CodeCache Idx Order Kaddr Hi Fit Body)as RegZ.
pose proof(YgSy input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D(Yn _ _ _ _ _ _ Sys CodeSite)U P(N.le_trans _ _ _ Time Ct)Sponge N(proj1(proj2 Ben))
RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
destruct(YfgZ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfeh input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
assert(WatchZ:Ykx h z bs tx msg fence first ev rec addr).
{ split;[exact(Yp1 h en z _ _ _ _ _(proj1 WatchEn)RegZ)|].
exact(YNt en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1(proj1(proj2 Bz))))HighZ). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Yf6 h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|]]].
exact(conj(watch_frame h z u _ _ _ _ _ _ _ _ eq_refl WatchZ)(conj Tail(eq_trans F Ft))).
Qed.
End QbZs.

Module QbZt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbY4 QbVy QbHP QZq QCx Q8s QbVf Qo2 QbCr Qe2 QT Qng QbHW QbM QaU QgF Qbq Qlc QQ QbP QeF Qab Qcg Qao QJ Qbw Qag QN QkE Qd8 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma YgWE {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r addr:
Yex ev rec addr ->
Ykx h x bs tx msg fence first ev rec addr ->panSem.code x=Yi ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\Ykx h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPV x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
split;[exact(YUZ h x z _ _ _ _ _(conj G(conj D(conj B Low))) (proj1 Watch))|].
exact(YNt x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 Watch)
(proj1(proj1(Yfh3 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)))High). }
split;[exact N|split;[exact(Yfh3 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YRY x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma YgWF {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r addr:
Yex ev rec addr ->
Ykx h x bs tx msg fence first ev rec addr ->mapped x ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->
Ya3 z ev rec/\Ykx h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch M B Buf Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\Ykx h u bs tx msg fence first ev rec addr).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);split;[exact(Y4z h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yen s t ev E Fp)|split].
- exact(YUZ h s t _ _ _ _ _(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) (proj1 G)).
- exact(cellP_data s t ev rec addr _ E(proj2 G)). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgWE u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o addr Clear K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YO1 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(watch_stack copy_pc h y z ev rec 3 r _ _ _ _ _ addr CheckPC My Fr Gap Clear R Lf K).
Qed.
End QbZt.

Module QbZu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QkP QbVy QbZs QbSI QbSJ QCx Q8s QbVf QbZt QT QU Qke QeZ Qd3 Qan QaJ QaF QbM Qaj Qn5 QaC QaU QgF QqH QdH QdX QQ Qa8 QbP Qbm Qfv QwZ Qab Qai QaE Qao QJ QaV Qac Qag Qoy Qiu Qaa QN QGL QG Qat Qd8 Qaz Qgy Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YgWG input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 h ->Yad h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yex ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ykx h y bs tx msg fence first ev rec addr.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Clear Lo Cell Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgWD input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Clear Lo Cell Run Good Ty)
as[(Done&Saved)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&Tail&Frame)].
- exact Saved.
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y6N h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y8g h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgWF u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r addr Clear Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(watch_frame h last y _ _ _ _ _ _ _ _ Frame Cl).
Qed.

Theorem YgWH input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 s ->Yad s ev ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w 60)) ->
evaluate(YA,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yex ev rec addr ->YeC ev rec addr ->cellP s ev rec addr(memory s addr) ->
YeP s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=60).
assert(Byte:List.In op YAT)by(unfold op;cbn;auto 8).
set(en:=Ya0 s(n2w op)).
pose proof(YiO _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YtW op))h ->
Yl h=Yl s ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
Ykx s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.

change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yen s h ev(f_equal(@Yy _)Eq)Buf)as Bh.
assert(Rh:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
assert(E:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite E;exact(cellP_data s h ev rec addr _(f_equal(@Yy _)Eq)Cell)).
destruct(YgWG input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Clear Lo Ch Run Good)as(Reg&Cy).
split;[|now rewrite E in Cy].
refine(Yp1 s h y _ _ _ _ _(Yuy s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ykx s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main sys en z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 Ms)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main sys en z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 Ms)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(Yuy s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yuy s u t _ _ _ _ _ End _).
refine(Yp1 s z u _ _ _ _ _ Reg _).
destruct(Ytt entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yti z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QbZu.

Module QbZv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QWf QbZu QY QT Qfb Qan QaJ QZ QaF QbM Qaj QaC QQ QbT Qa8 QbP Qbm Qai QJ QN QG Qaz Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Lemma YgWI input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yd8 s ->Yad s ev ->Y8 s ->
eval s Yaq=Some(ValWord(n2w 60)) ->
evaluate(YA,s)=(None,t) ->
YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main KeyGap After Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Live as(N&J& ((Ev&Cur&Empty&St) &L) &Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(YcD s ev rec Sx)as Rec.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(YuG s ev Buf Arena(Copy ev Ev))as(H32&_&_&Align&_).
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(YgG9 ReadCopy input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D M Sys Site Time Copy Buf Live Floor U P Fetch Call Low(ex_intro _ _(conj H32 Align)))as(((New&_) &Obs) &_).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yq in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yj.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(proj2(YgWH input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(ev+n2w 112)%w
D Copy Buf Sys Site U P Time Floor Order N Rec J Ix L Fetch Call Before KeyGap After
(conj _(conj _(conj _(conj _ _))))_(conj Sx(conj _ eq_refl)))).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- apply Ne;lia.
- apply Ne;lia.
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- destruct St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&_).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;rewrite Off by lia;lia.
Qed.
End QbZv.

Module QbZw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import ListNotations.
Import Qeo QbXc QOu Qar Qe2 Qap Qbq QQ QeF Qcg Qac Qbj QN QEo Qad.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.


Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@YGf F bs pl rows n bo arr tx log builder msg fence first).

Lemma YgWJ(o s t:state 64 F):
Yl t=Yl s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Y1M bs pl rows n bo arr tx log builder msg fence first o s t A
(YgRi bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.

Lemma YgWK(o s t:state 64 F):
E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp&_&_&_&H&Al&Max&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H
ltac:(unfold Yo;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max)
(K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Y1M bs pl rows n bo arr tx log builder msg fence first o s t A
(YgRj bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.

Lemma YgWL(o s t:state 64 F):Yle s t ->E o s ->E o t.
Proof.
intros(G&D&B&W)A;refine(YgWK o s t A D B _ W);intros;now rewrite G.
Qed.

Lemma YgWM stmt(o s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->E o s ->E o t.
Proof.
intros Static M Fr St Run Flow A.
destruct(Ys5 stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgWK o s t A D B _ W);intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Steps.
End QbZw.

Module QbZx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbXc QbHP QZq QbHQ Qxf QMa QbZw QbHK QbXf Qpm Qar Qe2 QY QU Qau Qff QcH QbM Qaj Qn5 QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qag Qbo Qaa QN QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgWN input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YGf bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YGf bs pl rows n bo arr tx log builder msg fence first h t/\(Ydy h ev ->YhB h t ev rec) \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YGf bs pl rows n bo arr tx log builder msg fence first h u/\(Ydy h ev ->YhB h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydy h ev ->YhB h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Yfgd h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YgWL bs pl rows n bo arr tx log builder msg fence first h h t H Rows)|intro Al;exact(YpN h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YgWL bs pl rows n bo arr tx log builder msg fence first h h u3 H3 Rows)as Rows3.
assert(G3:Ydy h ev ->YhB h u3 ev rec)
by(intro Al;exact(YpN h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yef(effect_function YtO 2)Ye8=true)by(vm_compute;reflexivity).
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(YgWJ bs pl rows n bo arr tx log builder msg fence first h l3 t F3(YgWM bs pl rows n bo arr tx log builder msg fence first Ye8 h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(YmL h l3 t ev rec(f_equal(@Yy _)F3)).
exact(YF7 h u3 l3 ev rec(G3 Al)(YC9 Ye8 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(YgWM bs pl rows n bo arr tx log builder msg fence first Ye8 h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(YgRx u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as KeepRecords.
pose proof(Y1M bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4(conj RM5 KeepRecords))as Rows5.
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YpN h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YF7 h u3 u4 ev rec(G3 Al)(YC9 Ye8 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbZx.

Module QbZy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbXc QbZw Qh2 QM7 QbM Qx6 QQ QbP Qi7 QJ Qb4z QN QdB QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Example expand_counter_frame:List.Forall YdGy rollback_counter_keys.
Proof. repeat(apply Forall_cons;[unfold YdGy;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma YgWO {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
YGf bs pl rows n bo arr tx log builder msg fence first o x ->YGf bs pl rows n bo arr tx log builder msg fence first o t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Rows.
refine(YgWK bs pl rows n bo arr tx log builder msg fence first o x t Rows Dom Be _ Low).
intros key I;apply K;cbn in I|-*;tauto.
Qed.
End QbZy.

Module QbZz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA Qbg QaB QIF QbXb QD6 QbZ3 QbWQ QY QT QU Qbf QdI Qbh QMt Qr2 QQ QcI Qaw QR1 Qab QbD Qag Q5k Q0d QaI Q7w QN Qaz QaQ Qam QaW Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Lemma YgWP {F}(s t:state 64 F)tx msg:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yfu s t tx msg.
Proof.
intros E D B;split;[unfold Yj;now rewrite(f_equal fst E:memory t=memory s)|exact(Y5x s t tx E D B)].
Qed.

Theorem YgWQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Yfu s t tx msg.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
pose proof Prefix as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgWP s t tx msg Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en bs tx msg fence first O Prefix Before De Be)as Pre.
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(Yg7 en entry _ _ _ _ _ _ eq_refl Pre)as Re.
pose proof(Ydbi entry z bs pl rows n bo arr tx log builder msg fence first Re Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(Yg7 z u bs tx msg fence first O eq_refl Ck)as Tu.
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf5d u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(Yg7 z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Tmid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YgB s en t tx msg(YgWP s en tx msg Before De Be)_).
refine(YgB en entry t tx msg(Ygy en entry tx msg eq_refl)_).
refine(YgB entry z t tx msg _ _).
+exact(YgV7 entry z bs pl rows n bo arr tx log builder msg fence first Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around Re).
+refine(YgB z u t tx msg(Ygy z u tx msg eq_refl)_).
refine(YgB u mid t tx msg _(YgWP mid t tx msg All D B)).
exact(YgRg u mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8) "k" buf
Tu Tmid ltac:(unfold tx_rows;cbn[List.In];tauto) (or_intror eq_refl)Mu Key Write).
Qed.
End QbZz.

Module Qba0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbXc QIF QbZz Qar QT QU QbHM QbHN Qan Qaj QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QbXj QG8.
Theorem YgWR input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yfu ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Key0 Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by exact(YCC ex en _ _ _ Key0 eq_refl eq_refl eq_refl).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj2(YgRn input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as CacheZ.
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YgWQ en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
refine(YgB ex en ef tx msg(Ygy ex en tx msg eq_refl)_).
refine(YgB en z ef tx msg CacheZ _).
refine(YgB z en2 ef tx msg(Ygy z en2 tx msg eq_refl)_).
refine(YgB en2 z2 ef tx msg Cache2 _).
refine(YgB z2 last2 ef tx msg(Ygy z2 last2 tx msg Final)_).
exact(Ygy last2 ef tx msg(eq_trans Ft1 Ft2)).
Qed.

Theorem YgWS input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yfu ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr High Fit Run.
exact(YgWR input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge RM C Idx Order Addr(or_introl(conj High Fit))Run).
Qed.
End Qba0.

Module Qba1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbXc QIF QbZz Qar QT QU QbHM QbHN Qan Qaj QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qba0.
Theorem YgWT input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yfu ex ef tx msg.
Proof.
intros D start Sys Visit.
exact(YgWS input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target
D(Qaa.Yn _ _ _ _ _ _ Sys Visit)).
Qed.
End Qba1.

Module Qba2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbXc QZq QbZx QbHV QbZy QbSD Qba1 QbHO Qxf QMa QbZw Qar QT QU Qnk Qh2 Qan Qff QZ QbM Qaj Qx6 QaU QQ Qa8 QbP Qab Qai QJ QaV Qac Qag Qbo Qaa QN QbGO QG Qd8 Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgWU input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YGf bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YGf bs pl rows n bo arr tx log builder msg fence first h t/\(Ydy h ev ->YhB h t ev rec) \/
YzL fb h ev(strlit "warm_after_charge") /\YzL fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzO u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YGf bs pl rows n bo arr tx log builder msg fence first h u/\(Ydy h ev ->YhB h u ev rec) /\
evaluate(YzO,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Rows Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgWN input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Root Buf Bh U P Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgWO start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval RowsX)as RowsY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaO _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgWT input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body)as RecZ.
destruct(YfgZ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
pose proof(Y1M bs pl rows n bo arr tx log builder msg fence first h en z
(YgWJ bs pl rows n bo arr tx log builder msg fence first h y en Frame RowsY)
(conj(proj1(proj2(proj1(proj2(proj2 Bz)))))RecZ))as RowsZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfeh input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydy h ev ->YhB h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Yc9 dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YrP start dx C Inside)as(amount&Arg&Small).
pose proof(YZu start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YmL h y u5 ev rec(f_equal(@Yy _)Frame)Gy)as G5.
refine(YpN h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Yf6 h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YgWJ bs pl rows n bo arr tx log builder msg fence first h z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End Qba2.

Module Qba3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbXc QbHP QZq Q8s QbZw Qo2 QbCr Qe2 QT Qng QbHW QbM QaU Qbq Qlc QQ QbP QeF Qab Qcg Qao QJ Qbw Qag QN QkE Qd8 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma YgWV {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
YGf bs pl rows n bo arr tx log builder msg fence first h x ->panSem.code x=Yi ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YGf bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPV x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(YgWL bs pl rows n bo arr tx log builder msg fence first h x z(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yfh3 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YRY x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma YgWW {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
YGf bs pl rows n bo arr tx log builder msg fence first h x ->mapped x ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->
Ya3 z ev rec/\YGf bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows M B Buf Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YGf bs pl rows n bo arr tx log builder msg fence first h u).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y4z h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yen s t ev E Fp)(YgWL bs pl rows n bo arr tx log builder msg fence first h s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgWV u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YO1 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YgWM bs pl rows n bo arr tx log builder msg fence first copy_pc h y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End Qba3.

Module Qba4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbXc Qba1 QbHO QT QU Qan QZ Qa8 QbP Qai Qcg QJ QaV QN QG Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem YgWX input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Y8 en ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
let Rows:=YGf bs pl rows n bo arr tx log builder msg fence first o in
Rows en ->Ya3 z ev rec/\Rows z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Rows Pre.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaM _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

destruct(Yfga input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&Post&_) &_).
split;[exact Stack|].
refine(Y1M bs pl rows n bo arr tx log builder msg fence first o en z Pre(conj Post _)).
pose proof(YaO _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YgWT input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge R Cache Idx Order Key Hi Fit Run).
Qed.
End Qba4.

Module Qba5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QbXc QXV QbHP QbZw QbHK QbXf Qar Qe2 QT QU Qke Qnk Qau Qan QZ QcH Qaj Qn5 QgL QaU Qbq QqH QdX QQ QbT Qa8 QbP QeF Qab Qai Qcg QJ QeI Qaa QN QkE QG Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem YgWY input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
let Rows:=YGf bs pl rows n bo arr tx log builder msg fence first h in
(ext=true ->forall en z v aa ak,
reached main sys(YAW ext)en ->Y8 en ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YAW ext,en)=(Some(panSem.Return v),z) ->
Rows en ->Ya3 z ev rec/\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgD _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(YgWL bs pl rows n bo arr tx log builder msg fence first h h t Done Init)|apply(YgWJ bs pl rows n bo arr tx log builder msg fence first h l1 t F1)].
pose proof(YgWL bs pl rows n bo arr tx log builder msg fence first h h u1 Keep1 Init)as Rows1.
destruct(YfgG _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(YgWJ bs pl rows n bo arr tx log builder msg fence first h l2 l1 F2).
pose proof(YgWL bs pl rows n bo arr tx log builder msg fence first h u1 u2 Keep2 Rows1)as Rows2.
destruct(YfgE _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(YgWL bs pl rows n bo arr tx log builder msg fence first h u2 l2 Done Rows2)|apply(YgWJ bs pl rows n bo arr tx log builder msg fence first h l3 l2 F3)].
pose proof(YgWL bs pl rows n bo arr tx log builder msg fence first h u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YgWM bs pl rows n bo arr tx log builder msg fence first chg h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(YgWM bs pl rows n bo arr tx log builder msg fence first chg h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start Yxz u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(Y1M bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4
(conj(proj1(proj2(proj1(proj2(proj2 B5)))))
(YgRx u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5(proj1(proj2(proj1(proj2(proj2 B5))))))))as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YgWJ bs pl rows n bo arr tx log builder msg fence first h last l3 Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YAW ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YgWJ bs pl rows n bo arr tx log builder msg fence first h u5 en eq_refl Rows5).
assert(HZ:Ya3 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(Y1M bs pl rows n bo arr tx log builder msg fence first h en z RowsE
(YgRn input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(proj1 RowsE))). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YgWM bs pl rows n bo arr tx log builder msg fence first T h u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr
(YhZ z u6 ev rec eq_refl(proj1 HZ))Tail Lf
(YgWJ bs pl rows n bo arr tx log builder msg fence first h z u6 eq_refl(proj2 HZ))).
Qed.
End Qba5.

Module Qba6.
Import Qba4 QVE.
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
Import QjA QbXc Qba5 QbHP QbZw QbSC QT QU QeZ Qan QaJ Qap Qaj QaU QqH QdH QQ Qa8 QbP Qbm Qfv Qab Qai QaE Qcg QJ QaV Qac Qag Qoy Qiu Qaa QN QGL QG Qat.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma YgWZ {F} main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
List.In op YAT ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
let Q:=YGf bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start(Yh(YtW op))h ->
Yl h=Yl a ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
Q y/\Ya3 y ev rec) ->
evaluate(YA,a)=(None,out) ->Q out.
Proof.
intros Byte Site Fetch M Fe Gap Low Q Body Call.
set(en:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x/\Ya3 x ev rec ->Q y/\Ya3 y ev rec).
{ intros x y SF(I&St);split;[exact(YgWJ bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(YhZ x y ev rec(f_equal(@Yy _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z/\Ya3 z ev rec).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz&Sz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YgWJ bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(YgWK bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros addr Hi;apply Words;lia.
Qed.

Theorem YgWa input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->
YGf bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YAT)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YgWZ main sys s t ev rec op bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YgRi bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yfgc input ctxt s0 k _ YCl Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgc input ctxt s0 k _ hash_tail Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgc input ctxt s0 k _ size_tail YBo true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
}
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[|exact(proj1 Ly)].
refine(Y1M bs pl rows n bo arr tx log builder msg fence first s h y(YgRi bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)_).
destruct Kind as[->|[->| ->]].
- exact(YgWY input ctxt s0 k _ YCl Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- exact(YgWY input ctxt s0 k _ hash_tail Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- refine(YgWY input ctxt s0 k _ size_tail YBo true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgWX input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak'
D Sys Visit U V Time Floor Order Arena Ben Addr Body Rows).
Qed.
End Qba6.

Module Qba7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QbXc Qba2 QbSI QbSJ Q8s Qba3 Qba6 QbZw QT Qke Qan QaJ QaF QbM Qaj Qn5 QaU QqH QdH QdX QQ Qa8 QbP Qbm Qfv Qab Qai Qcg Qao QJ QaV Qac Qag Qaa QN QG Qd8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YgWb input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 h ->Yad h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YGf bs pl rows n bo arr tx log builder msg fence first h h ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ya3 y ev rec/\YGf bs pl rows n bo arr tx log builder msg fence first h y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgWU input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site Time Order Bh Live Floor U V Rows Run Good Ty)
as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y6N h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y8g h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgWW u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YhZ last y ev rec(f_equal(@Yy _)Frame)St)(YgWJ bs pl rows n bo arr tx log builder msg fence first h last y Frame Cl)).
Qed.

Theorem YgWc input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 s ->Yad s ev ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w 60)) ->
evaluate(YA,s)=(None,t) ->
YGf bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgWZ main sys s t ev rec 60 bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YgRi bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yen s h ev(f_equal(@Yy _)Eq)Buf)as Bh.
assert(Rh:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
destruct(YgWb input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Ch0 Run Good)as(Stack&Ry);exact(conj(Y1M bs pl rows n bo arr tx log builder msg fence first s h y
(YgRi bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)Ry)Stack).
Qed.
End Qba7.

Module Qba8.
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
Import QKI QPb QY Qd3 Qj8 Qet QaJ QZ QaF QSN QtZ QgF QQ QbP Qbm Qzm Qcu QJ QN QG QkM Qtn.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.



Lemma YgWd(op:word 8):
Yesp op ->
YpZ(w2n op)=true \/w2n op=53 \/exists c,w2n op=YFl c.
Proof.
intros[Static|[Push|[Swap|[Data|[Jump|(e&Ex)]]]]];[ | | |now right;left|now right;right|].
all:left;unfold YpZ,YdDO,YdCe.
- do 3(apply orb_true_iff;right);exact Static.
- apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- rewrite Ex;destruct e;reflexivity.
Qed.

Lemma YgWe input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
(w2n op=53 \/exists c,w2n op=YFl c) ->
eval a Yaq=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->
YF out ev/\Yj out ev 112=Yj a ev 112/\
(forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
Proof.
intros D start Site Test Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(proj1 Live)as Sx.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(x:=(ev+n2w 112)%w).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:YlN ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:Ydw a out ev rec/\memory out x=memory a x).
{ destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(conj(YfMd input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)
(YfN8 input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfN7 input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))
Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(YfLe c a out ev rec Fetch M Fe Gap Sx Call)
(YfMk c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
destruct Post as((Wo&Obs) &Ptr).
split;[exact(proj1(proj1 Wo))|split;[exact Ptr|]].
intros addr High;apply Obs;split;[right;exact High|intro E;subst addr;lia].
Qed.
End Qba8.

Module Qba9.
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
Import QcM Qb4I QfJ Q6d QbR6 QY QnZ QfN QaF QaC Qu1 QsJ QeN QN Qaq Qad Qbp QbNl.
Open Scope N_scope.
Local Opaque Yi evaluate.




Lemma YgWf {F}(s t:state 64 F)ev rec:
Yct s ev rec ->
(forall a,Yec s ev a ->memory t a=memory s a) ->
forall b len,YcI t ev b len ->YcI s ev b len.
Proof.
intros Pk Keep b len[Del|(l&cap&Slot&Data&Size&Rest)].
- left;exact(YfIg s t ev rec b len Pk Keep Del).
- destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
right;exists l,cap.
unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data(conj Size Rest))).
Qed.

Lemma YgWg {F}(s t:state 64 F)ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo:
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YF s ev ->YF t ev ->(forall b len,YcI t ev b len ->YcI s ev b len) ->
(forall l data cap,Yj t ev 88=panSem.Word l ->Yj t l 0=panSem.Word data ->Yj t l 16=panSem.Word(n2w cap) ->
Yj s ev 88=panSem.Word l/\Yj s l 0=panSem.Word data/\Yj s l 16=panSem.Word(n2w cap)) ->
table_heap_frame s t hp stop ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
((exists ws item,YaC s ws item) \/hp=stop) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yfy t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((Res&Pack) &Clear&Capacity)E Et Back Log Frame Keys W Earlier Before After.
assert(Id:forall e,YF t e ->e=ev).
{ intros e A;unfold YF in A,Et;rewrite Et in A;now injection A. }
pose proof Frame as[Ptr Top Al Span Bs Ts Dom Byte Words].
split;[split|split].
4:{ intros e Ae l data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct(Log l data 1 Slot Data Tiny)as(S0&D0&Tiny0);exact(Capacity ev E l data S0 D0 Tiny0). }
- intros e A l data cap Slot Data Size Small Heap;rewrite(Id e A)in Slot.
destruct(Log l data cap Slot Data Size)as(Slot0&Data0&Size0).
destruct(Res ev E l data cap Slot0 Data0 Size0 Small Heap)as(H&owns&Rt&O).
split;[exact H|exists owns;split;[|exact O]].
exact(YFz s t bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Byte Words).
- intros e A;rewrite(Id e A).
refine(YgAn bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp stop
(Pack ev E)Frame _ _ _ Before After _);try(apply Keys;cbn;tauto).
intros b len U;left;exact(Back b len U).
- intros e A(w&q&b&len&c&k&Cache&Alloc&Seg&Rest);rewrite(Id e A)in Alloc.
destruct Earlier as[(ws&item&C)|EqHp].
2:{ subst stop;apply(Clear ev E);exists w,q,b,len,c,k;split;[|exact(conj(Back b len Alloc)(conj Seg Rest))].
destruct Cache as(h&H&Aligned&Cap&Low&Ready).
unfold Yo in Top,H;rewrite Top in H;injection H as<-.
exists hp;refine(conj Ptr(conj Aligned(conj Cap(conj Low _)))).
refine(Yis t s hp hp w q Ready(N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Byte)_).
intros base bytes a Region Fit;symmetry;apply Words.
pose proof(YkU t hp w q Low Ready base bytes Region);unfold YB in Fit;lia. }
assert(Ct:YaC t ws item).
{ destruct C as(h&H&_&_&Low&Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yis s t hp stop ws item Ready(proj1 Span)W Dom Byte _).
intros base bytes a Region Fit;apply Words.
pose proof(YkU s hp ws item Low Ready base bytes Region);unfold YB in Fit;lia. }
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj C(conj(Back b len Alloc)(conj Seg Rest))).
Qed.

Lemma YgWh {F}(s t:state 64 F)ev rec hp stop bs pl rows n bo arr tx log buf address msg fence first lo:
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YF s ev ->YF t ev ->Yct s ev rec ->
(forall a,Yec s ev a ->memory t a=memory s a) ->
table_heap_frame s t hp stop ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(exists ws item,YaC s ws item) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yfy t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Head E Et Pk Keep Frame Keys W Earlier Before After.
refine(YgWg s t ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo Head E Et
(YgWf s t ev rec Pk Keep)_ Frame Keys W(or_introl Earlier)Before After).
intros l data cap Slot Data Size.
destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
Qed.
End Qba9.

Module QbaA.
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

Import QN2 Qeo QRN Qgl Qe2 QY QT Qa3 QU Qd3 Qf4 Qb3 QtM QZ QbF QkD QfN QpU QBl Qkf QaU Qbq QQ QbP QeF QdL QsJ QwG Q5f QaS Qoy Qkm Qkr Qaq QdB QEo QkM QHT Qgy Qad Qae.
Open Scope N_scope.

 
Definition logFields {F}(Q:state 64 F)(x:state 64 F)(ev:word 64):=
Yj x ev 112=Yj Q ev 112/\
(forall a,w2n ev+280<=w2n a ->memory x a=memory Q a) /\
forall l data cap,Yj x ev 88=panSem.Word l ->Yj x l 0=panSem.Word data ->
Yj x l 16=panSem.Word(n2w cap) ->
Yj Q ev 88=panSem.Word l/\Yj Q l 0=panSem.Word data/\
Yj Q l 16=panSem.Word(n2w cap).

Lemma logFields_refl {F}(s:state 64 F)ev:logFields s s ev.
Proof. split;[reflexivity|split;[intros;reflexivity|intros;auto]]. Qed.

Theorem packet_state_preciseLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,Yec s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->
logFields Q s ev ->Yt5 t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Ptr(Slot0&Upper&Sq);split;[exact(YR5 s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
split;[exact(eq_trans Ptr Slot0)|split;[intros a A;exact(eq_trans(High a A)(Upper a A))|]].
intros l data cap Slot Data Size;apply Sq;unfold Yj in Slot,Data,Size.
all:pose proof(proj1 Ps)as(tab&keys&nodes&ord&max&size&stride&Name&_);
rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
- exact Slot.
- rewrite Own in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]);exact Data.
- rewrite Own in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]);exact Size.
Qed.

Theorem swap_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail i j sp hp rv:
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->mapped s ->
Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yay s ev rec ->
(forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->Yt5 t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye2X s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaJ in*;rewrite G;exact A.
- intros a A;apply Keep;unfold Ylw.
destruct(YRj s ev rec b(w2n c)hp(YeK s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ylw;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ylw.
destruct(YGR s p r b0 len a(YeK s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yz)with scratchStart in Hi2;left;lia.
- unfold Yj;apply Keep;unfold Ylw.
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem stack_phrase_packetLog {F}(Q:state 64 F)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->
Y0X s ev rec ->Yj s ev 88=panSem.Word l ->YCn s ev rec l ->
evaluate(stmt,s)=(r,t) ->YaW r ->logFields Q s ev ->Yt5 t ev rec tail/\logFields Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Ys5 stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YtZ s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YlN ev rec a ->YtZ s ev a ->memory t a=memory s a)
by(intros a K A;exact(YfAn stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YlN ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YP5 YdAI Yiy YlS];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YRj s ev rec base(w2n cap)hp(YeK s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YfAo s ev rec hp a(YeK s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YGR s p q b len a(YeK s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
- unfold Yj;apply KeepC;[split|apply Ba;right;rewrite Off by lia;lia].
+right;rewrite Off by lia;lia.
+intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
Qed.

Theorem exception_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp err rv:
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->mapped s ->
Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->Yt5 t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(YnI s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->YeC ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(YfAl s ev rec hp a(YeK s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YGR s p q b len a(YeK s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb;lia.
- unfold Yj;apply Keep;split.
+intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
+intro E;apply(f_equal(@w2n 64))in E;rewrite R32,Off in E by lia;lia.
Qed.
End QbaA.

Module QbaB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN2 Qeo QbaA Qe2 QY QT Qah QU Q1a Q0Q QeZ Qj8 Qfb Qb3 QN4 QCs QbAA Qet QaJ QZ Qap QfN QJe QJa QlJ QGQ QU8 QII QXS QaU Qa1 Qbq QQ QbP Qbc Qbm QeF QdL QwG QiP QaE QKy Qag QaS Qkw Qkm QN Qaq Qat QbA9 QPM QHT Qae.
Open Scope N_scope.

Definition xinvLog {F}(Q:state 64 F)(ev rec:word 64)tail l(x:state 64 F):=xinv ev rec tail l x/\logFields Q x ev.

Lemma logFields_mem {F}(Q:state 64 F)(x y:state 64 F)ev:memory y=memory x ->logFields Q x ev ->logFields Q y ev.
Proof.
unfold logFields,Yj;intros Mem;now rewrite Mem.
Qed.

Lemma xinvLog_data {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->Yy y=Yy x ->memaddrs y=memaddrs x ->xinvLog Q ev rec tail l x ->xinvLog Q ev rec tail l y.
Proof. intros N D A(X&S);exact(conj(Yhg x y root stack ev rec tail l N D A X)(logFields_mem Q x y ev(f_equal fst D)S)). Qed.

 
Lemma logFields_scratch {F}(Q:state 64 F)(s t:state 64 F)ev rec:
Yct s ev rec ->YH ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->logFields Q s ev ->logFields Q t ev.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&T&_&_&
(l&data&count&max&Name&_&Low&Top&_) &_)Fr Keep(Ptr&Upper&Sq).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split.
- unfold Yj;rewrite Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Ptr.
- split;[intros a A;rewrite Keep by lia;exact(Upper a A)|].
intros header d c Slot Data Size;unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yj in Name;rewrite Name in Slot;injection Slot as<-.
rewrite Keep in Data,Size by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Sq l d c Name Data Size).
Qed.

Lemma xinv_phraseLog {F}(Q:state 64 F)stmt(x y:state 64 F)root stack ev rec tail l fuel rr:
nested_frames root stack((ev,rec)::tail) ->Yef(effect_function YcH fuel)stmt=true ->mapped x ->
xinvLog Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaW rr ->xinvLog Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx&Sq)E Good;split;[exact(YfBA stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YQL x ev rec tail Px)as(hp&Hp).
exact(proj2(stack_phrase_packetLog Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtLog {F}(Q:state 64 F)(z t:state 64 F)root stack ev rec tail l exn:
mapped z ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YvR,z)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Mz N(Lz&Sq)Er Handler;split;[exact(YfBH z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yhs z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as(Sz&Pz&_&_).
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcD z ev rec Sz)as Rlow.
destruct(YQL z ev rec tail Pz)as(hpz&Hpz).
destruct(exception_keeps_packetLog Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_&Su).
exact(logFields_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvLog Q ev rec tail l s ->evaluate(YPn,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live&Sq)Run Good.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcD s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yz)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:Yay u ev rec).
{ apply(Ye1P s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->Yev s p b len ->forall a,YB b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YBF s p q)by(destruct In as[E|In];[injection E as<- <-;exact(YeK s ev rec Act)|exact(YeK s p q(Tl p q In))]).
destruct(YGR s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(YfAb s u root stack ev rec tail hp N Ps Hp(YzT s u M Mu)).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yj;rewrite Fk by lia;exact L88. }
assert(Flow:YaW r)by(destruct r;exact Good||exact Logic.I).
assert(Squ:logFields Q u ev)by exact(logFields_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseLog Q YQu u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvLog_data Q z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply YzT;[exact(YQ _ _ _ _ Tail Mu)|exact(YQ _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvLog Q ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixLog Q u t root stack ev rec tail l hp nbytes r(YQ _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YbtH b Range)as L.
unfold routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtK b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(xinv_immediate_bodyLog Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvLog_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply YzT;[exact(YQ _ _ _ _ Body M)|exact(YQ _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:
95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
xinvLog Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=Ya0 s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchLog Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l op fuel:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z).
{ intros z r Run Flow;unfold Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(xinv_phraseLog Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem swap_dispatch_packetLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvLog Q ev rec tail l x).
change(P t).
refine(YfAu ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvLog_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx&_) &_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx&Px&Plx&Lx) &Sq)E.
destruct(YQL x ev rec tail Px)as(hp&Hp).
destruct(Ye2b x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye2X x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ylw;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py&Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+unfold Yj in*;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l b:
144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=Ya0 s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetLog Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsLog {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l i j sp rv:
nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->
Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvLog Q ev rec tail l x ->
evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvLog Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0&Sq)E;split;[exact(YfBB x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx&Px&Plx&Lx).
destruct(YQL x ev rec tail Px)as(hp&Hp).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvLog Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
xinvLog Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(xinvLog_data Q u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsLog Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Theorem extended_swap_packetLog {F}(Q:state 64 F)exchange(s t:state 64 F)root stack ev rec tail l:
eval s Yaq=Some(ValWord(n2w(YKz exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(en:=Ya0 s(n2w(YKz exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;destruct(Ye3q exchange)as(Route&Look).
apply(YfB9 en z _ _ _(xinvLog Q ev rec tail l)r Route Look eq_refl M
(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinvLog Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(YfB8 ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|
refine(YfB7 ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinvLog Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedLog Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w(YKz exchange))k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

 
Theorem xinv_extended_bank_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:
YpZ b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
xinvLog Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(extended_swap_packetLog Q false s t root stack ev rec tail l Fetch M N Live Call).
+exact(extended_swap_packetLog Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetLog Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(xinv_push_byteLog Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(xinv_static_byteLog Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End QbaB.

Module QbaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QFh Qir Qba9 QbVm Q6d QbR8 Qok QbaB QY Qah Qj8 Qfb Qet QaJ QaX Qbe Qb4 QcO QaC QbB Qa4 QQ QbP Qbm Qab QaE Qcu QAt QbCX Qkm QN Qat Qad.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Import Qc4 Qak QbWQ Qtz QaI Qbj QaQ Qas Qaq QZ Qac.

Lemma YgWi {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yam x bs pl rows n bo arr tx log builder msg fence first ->
Yo x hp ->YgOQ x y tx ->
exists a,w2n a+8<=w2n hp/\memory y a<>memory x a.
Proof.
intros(top&_&_&_&H&_&_&_&Tx&Fence&Msg&End&_)
Ptr(spec&old&r&stop&broken&Kind&Hp&Slot& ((Low&Width&Stride&Rep) &_) &_&_&_&_&_&Damage).
unfold Yo in Ptr,H,Hp;rewrite Ptr in H,Hp;injection H as<-;injection Hp as<-.
destruct Damage as[Cell|(base&len&a&Seg& (Lo&Hi) &Diff)].
- exists(tx+n2w(record_offset spec))%w;split;[|exact Cell].
assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists a;split;[|exact Diff].
destruct(YcA x hp _ _ _ _ Rep Low Stride base len Seg)as(_&_&Bound);lia.
Qed.

Definition YgWj {F}(x y:state 64 F):Prop:=
exists j,source_work YI YV x=Some j/\
(YbS x y j \/exists pc(op:word 8),
eval x(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 x)pc)Yaq=Some(ValWord(w2w op)) /\
~YeJ(Ybm(Ya5 x)pc)op).

Lemma YgWk {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf address lo:
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YV,s)=(None,t) ->YgOQ s t tx ->YgWj s t.
Proof.
intros M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_)R Run Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN YI YV s)as(j&W).
exists j;split;[exact W|].
destruct(YnJ s t j(proj1 M)Run W)as[Finish|(pc&u&op&k&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
right;exists pc,op;refine(conj Pc(conj Fetch _));intro Priced.
pose proof R as(hp&_&_&_&H&_&Max&_).
destruct(YgWi s t _ _ _ _ _ _ _ _ _ _ _ _ hp R H Bad)as(a&Limit&Diff).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD s ev rec(proj1 Xs))as Low.
destruct(YFu(Ybm(Ya5 s)pc)u ev rec hp op
Priced Fetch M Fr Low Gap(proj1(proj1 Xs))H Max Call)as(_&_&Keep).
apply Diff;rewrite(f_equal memory End:memory t=memory u);exact(Keep a Limit).
Qed.
End QbaC.

Module QbaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QMM QY Qj8 Qb3 QaJ QZ Qap QaF QQ Qbm Qcu QN Q89 Qi5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.



Lemma YgWl {F}(en out:state 64 F)ev rec(op:word 8):
(Yuc en op \/YtV en op) ->
eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->Yay en ev rec ->
evaluate(YA,en)=(None,out) ->
YF out ev/\Yj out ev 112=Yj en ev 112/\
(forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
Proof.
intros Short Fetch M Fe Gap Sx Call.
destruct(Yfg7 en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(_&Cells).
assert(Bank:Ydw en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfg5 en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg43 en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[exact(proj1(proj1 Wo))|split].
- unfold Yj;apply Cells;split.
+intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+rewrite Off by lia;lia.
+intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
+intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros a High;apply Obs;split;[right;exact High|].
intro E;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbaD.

Module QbaE.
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
Import QN2 QbEu QIi QiF QPb Qd3 Qfb Qet QaJ QZ QfN Qmz QQ QbP Qbm QsJ QwG QiP QJ QeN Qkm QN Qaq QG QkM Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.

Lemma YgWm(op:word 8):Ykf op ->
Yfb1(w2w op)=true/\YZJ(w2w op)=true.
Proof.
unfold w2w;intros[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;split;reflexivity.
Qed.

Theorem YgWn input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->Yfb1 op=true ->YZJ op=true ->
eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->evaluate(YA,a)=(None,out) ->forall x,Yec a ev x ->memory out x=memory a x.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
destruct(Y5m input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yz)with scratchStart in Hi.

pose proof Ps as(Act&Tl&_).
destruct(Yfb7 input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YlN ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(Yfb3 input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
End QbaE.

Module QbaF.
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
Import QbEu QbaE QbWQ QiF QbXJ QY QNG Qd3 Qfb Qet QaJ QZ QaF Qmz QbP Qbm QJ Qbj QaI QN QG QkM QaQ Qad Qee QaW Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YgWo(s t:S) (ev bs:word 64):Prop:=
YF t ev/\
(forall hp,Yo s hp ->w2n hp<=w2n Yz ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall a,a=(ev+n2w 112)%w \/w2n ev+280<=w2n a ->memory t a=memory s a).

Lemma YgWp input ctxt s0 k(s t:S)root stack ev rec tail l(op:word 8)bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Ykf op ->
eval s Yaq=Some(ValWord(w2w op)) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->
YgWo s t ev bs.
Proof.
intros D start Site Read Fetch Bs Low N Live Call.
destruct(YgWm op Read)as(Check&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(proj1 Live)as Sx.
pose proof(YcD s ev rec Sx)as Rec.
destruct(Y5m input ctxt s0 k s D Site)as(bsg&ws&Bsg&W&Fit).
rewrite Bs in Bsg;injection Bsg as<-.
destruct(Yfb7 input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fe Rec Gap(proj1 Sx)W Call)as((New&_) &_&Keep).
split;[exact New|split;[intros hp _ Max a Lo Hi;change(w2n Yz)with scratchStart in Max;apply Keep;lia|]].
intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlN ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Yfb3 input ctxt s0 k s t ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj _ eq_refl))Call).
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia.
Qed.

Lemma YgWq(s t:S)ev bs tx:
w2n bs<=w2n tx ->YgWo s t ev bs ->YgWo s t ev tx.
Proof.
intros Le(Act&Low&High);split;[exact Act|split;[|exact High]].
intros h H Max a L U;exact(Low h H Max a(N.le_trans _ _ _ Le L)U).
Qed.

Lemma YgWr(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->YF s ev ->YgWo s t ev tx ->
(Yvv s msg bs ->Yvv t msg bs) /\~YgOQ s t tx.
Proof.
intros(top&_&_&_&H&_&Max&BT&Tx&Fence&Msg&End&_)Order Ev(New&Low&High).
specialize(Low top H Max).
split.
- intros Located child Act.
unfold YF in Act,New;rewrite New in Act;injection Act as<-.
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;unfold Yj;rewrite High by now left.
refine(conj Slot(conj _(conj Key Place))).
destruct Place as[->|Above];[rewrite Low by(rewrite Yq by(pose proof(w2n_lt top);lia);lia)|rewrite High by now right];exact Field.
- intros(spec&hp&r&stop&broken&Kind&Hp&Slot& (Ready&_) &_&_&_&_&_&Damage).
unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
destruct Damage as[Cell|(base&len&a&Seg& (Lo&Hi) &Diff)].
+assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt top);lia);lia.
+assert(Mem:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Order spec _ Mem Slot)as Floor.
pose proof(YtS s top r base len Ready Seg)as Bound.
destruct Ready as(Base&_&Stride&Rep).
destruct(YcA s top _ _ _ _ Rep Base Stride base len Seg)as(_&_&Upper).
apply Diff;apply Low;lia.
Qed.
End QbaF.

Module QbaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTS QbaF QbRX QbR5 Q5m Qd3 Qet QaJ QZ Qaj QgF QQ QbP Qbm QJ QeN QN QG QkM QbDb Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgWs input ctxt s0 k(s t:S)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->(op=64 \/op=92) ->
eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->YgAk s bs tx msg fence first ->
evaluate(YA,s)=(None,t) ->YgWo s t ev tx.
Proof.
intros D start Site Test Fetch M N Live Chain Prefix Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1 Live)as Sx.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(lookup_effects input ctxt s0 k s t ev rec op bs tx msg fence first D Site Test Fetch M Fe Gap Sx Prefix Call)
as((Ok1&Ok2) &_&_&Low).
split.
- destruct Test as[->| ->].
+pose proof(YfNa input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
+pose proof(YfUV input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
- split;[intros hp Ptr _ a L U;apply(Low hp Ptr);[lia|exact U|right;lia]|].
pose proof Prefix as(P& (h&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&_) &_).
change(w2n Yz)with scratchStart in Hi.
intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlN ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
destruct Test as[->| ->].
+exact(YfNV start s t ev rec x bs(n2w 64)M0 Site ancestor_byte_checked Fetch Fe Gap Cls Hd Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfUJ input ctxt s0 k s t ev rec x D Site Fetch M Fe Gap Cls Hd ltac:(lia)Cell Call).
Qed.
End QbaG.

Module QbaH.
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
Import Qir Qb4I Qba9 Q6d Qx2 Q5m QPb Qah Qd3 Qfb Qet QaJ QZ QfN QaF QaC QgF QQ QbP Qbm QdL Qi7 QwG QN QkM Qad QsJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.


Import ListNotations.

Definition YgWt {F}(a out:state 64 F)ev rec:=
forall x,YlN ev rec x ->YeC ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YQi ->Ylw(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory out x=memory a x.

Lemma YgWu {F}(a out:state 64 F)root stack ev rec tail l hp:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yo a hp ->YgWt a out ev rec ->
(forall x,Yec a ev x ->w2n x+8<=w2n hp ->memory out x=memory a x) ->
forall x,Yec a ev x ->memory out x=memory a x.
Proof.
intros N Live Hp Cells Wint.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X];[exact(Wint x A X)|].
pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Cells x Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
Qed.

Lemma YgWv {F}(start a out:state 64 F)root stack ev rec tail l op
bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
eval a Yaq=Some(ValWord op) ->evaluate(YA,a)=(None,out) ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy a bs pl rows n bo arr tx log buf address msg fence first lo ->
YRz op=true ->YF out ev ->
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall x,w2n x+8<=scratchStart ->memory out x=memory a x) ->
YgWt a out ev rec ->
Yfy out bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After M N Live Fetch Call(ws&item&L&_&_&_&_& (Cache&_) &_)Head Check Active Keys Wint Cells.
pose proof Cache as(hp&Hp&Al&Hi&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(YgWh a out ev rec hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head
(proj1(proj1 Sx))Active Act _ _(YRC a out _ M Fetch Check Call)
(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Call)
(ex_intro _ ws(ex_intro _ item Cache))Before After).
2:{ constructor;[exact Hp|unfold Yo;rewrite Keys by(clear;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|intros x I;apply Wint;lia]. }
apply(YgWu a out root stack ev rec tail l hp N Live Hp Cells).
intros x _ Bound;apply Wint;lia.
Qed.
End QbaH.

Module QbaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb4I QbaH Qi4 QbRf QbRc Qng Qb3 QaJ Qap QbM Qpz QUM QQ QpA Qbm QiR QJ QN QG Qlx Qnz Qav.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Import ListNotations.

Lemma YgWw input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)YA s ->Ymr s v ->
~(v=81 \/exists rev,v=YKQ rev) ->QUM.Y24 s ->
mapped s ->Y8 s ->Yay s ev rec ->Yad s ev ->
eval s Yaq=Some(ValWord(n2w v)) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
evaluate(YA,s)=(None,t) ->
YRz(n2w v)=true/\YgWt s t ev rec.
Proof.
intros Decl Site Kind Other Kready M A X Buf Fetch Fr Lo Gap Call.
split.
{ destruct Kind as[->|[(Copy&_)|[Eq|[Rev|(Store&_)]]]].
- apply YgCY;clear;cbn;tauto.
- apply YgCY;clear - Copy;cbn;intuition congruence.
- exfalso;apply Other;now left.
- exfalso;apply Other;now right.
- destruct Store as[->| ->];[exact(YgCM true)|exact(YgCM false)]. }
pose proof(proj1 X)as St;pose proof(proj1 St)as E.
intros x Cls Out Rx N32 N40 _ Cp.
destruct Kind as[->|Kind].
- exact(YfY8 input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(YuG s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*exact(YfQ1 input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfQ1 input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfPj input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
*exact(YfVj input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+destruct Kind as[Eq|[Rev|(Store&Check)]].
*exfalso;apply Other;now left.
*exfalso;apply Other;now right.
*destruct(Ye4U s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(YfOx s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(YfOn s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
End QbaI.

Module QbaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbaF QbaH QbaI Qi4 Qau Qd3 Qfb Qb3 Qan QaJ QZ Qap QbM Qaj QoC QQ Qnt Qbm QdL Qi7 QiR QJ QN QG QkM Qad Qav Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgWx input ctxt s0 k(s t:S)ev rec(op:word 8) (bs hp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Ymr s(w2n op) ->
eval s Yaq=Some(ValWord(w2w op)) ->
Yo s hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->mapped s ->Y8 s ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->evaluate(YA,s)=(None,t) ->
YgWo s t ev bs.
Proof.
intros D start Site Read Fetch Ptr Max Low M Arena Buf Fe Gap Sx Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YRP start s M0(Yae guestAst _ s0 D)Site)as KR.
pose proof(YcD s ev rec Sx)as Rec.
assert(Cells:YgWt s t ev rec).
{ destruct(classic(w2n op=81 \/exists rev,w2n op=YKQ rev))as[Basic|Other].
2:{ exact(proj2(YgWw input ctxt s0 k s t(w2n op)ev rec D Site Read Other KR M Arena Sx Buf Fetch Fe Rec Gap Call)). }
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Basic as[Eq|(rev&Eq)];rewrite Eq in Fetch.
- intros a Cls Hd Ra N32 N40 _ Cell.
exact(YfNq s t ev rec a Fetch M Fe Gap Cls Hd Ra N32 N40 Buf Arena Cell Call).
- intros a Cls Hd Ra N32 N40 Out Cell.
exact(YfPK input ctxt s0 k s t rev ev rec a D Site Fetch M Fe Gap Cls Hd Ra N32 N40 Out Buf Arena Cell Call). }
destruct(YgFf input ctxt s0 k s t(w2n op)ev rec hp D Site Read KR M Arena Sx Buf Fetch Fe Rec Gap Ptr Max Call)as(St1&_&Mem).
split;[exact(proj1 St1)|split].
- intros h H _ a L U;unfold Yo in H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
- intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlN ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Cells x Cls Hd ltac:(lia) (Ne 32 ltac:(lia)ltac:(lia)) (Ne 40 ltac:(lia)ltac:(lia))_(conj Sx(conj _ eq_refl))).
+intros i I;unfold Ylw;cbn[YQi List.In]in I;lia.
+intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia.
Qed.
End QbaJ.

Module QbaK.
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
Import BBCopy QbS2 QbS5 QbS6 QHg QY Qet QcA QaJ QZ QaF QbM Qd5 QQ QbP Qbm QJ Qac QN QG Qav.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgWy(start s u t:S)root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached QG.entry_call start YA s ->
160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yad s ev ->Y8 s ->Yd8 s ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YjH s bs tx msg fence first ev ->
evaluate(YA,s)=(None,u) ->Yl t=Yl u ->
YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) /\
(forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End.
pose proof X as(((Ev&_) &_) & (Act&_) &_&L).
pose proof(YgEk s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L Res Lay)as Storage.
destruct(YuG s ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
destruct(Y5v start s u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms Nest X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as((New&_) &_&_&Keep&Slots&_).
assert(Mem:memory t=memory u)by exact(f_equal(@memory _ _)End).
split;[change(YF(Yl t)ev);rewrite End;exact New|].
split;[unfold Yj;rewrite Mem;exact(Slots 112(or_introl eq_refl))|].
split;[|rewrite Mem;exact Keep].
intros a Above;rewrite Mem.
destruct(YgEW start s u root stack ev rec tail l op _ _
M Site Range Fetch Ms Nest X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as((_&High) &_).
apply High;split;[now right|].
destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
intro Eq;rewrite Eq,Yq in Above by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QbaK.

Module QbaL.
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
Import BBCopy QbaK QbWQ QHg QbXJ QY Qet QaJ QZ QaF QbM QQ QbP Qbm QJ Qac Qb9 QaI QN Qaq QG QaQ Qbt QaW Qav.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgWz(start s u t:S)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached QG.entry_call start YA s ->
160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yad s ev ->Y8 s ->Yd8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YjH s bs tx msg fence first ev ->
evaluate(YA,s)=(None,u) ->Yl t=Yl u ->
(Yvv s msg bs ->Yvv t msg bs) /\~YgOQ s t tx.
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy(hp&old&fresh&warm&Lay)Res Call End.
pose proof(proj1(proj1(proj1 X)))as Ev.
destruct(YgWy start s u t root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first
M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End)as(New&Slots&High&Keep).
destruct Lay as(Ptr&_&_&_&Fit&FM&Top&Bound&_&_&_&Tx&_&Group&_).
split.
- intros Located child Active.
unfold YF in Active,New;rewrite New in Active;injection Active as<-.
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans Slots Slot)(conj _(conj Key Place))).
unfold Yj;destruct Place as[->|Above].
+rewrite Keep;[exact Field|right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+rewrite High by exact Above;exact Field.
- intros(spec&h&r&stop&broken&Kind&H&Slot& (Ready&_) &_&_&_&_&_&Damage).
destruct Damage as[Cell|(base&len&a&Seg&W&Diff)].
+assert(Small:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yj;apply Keep;right;left;unfold YB.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&row&post&Eq&Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Field;rewrite Slot in Field;injection Field as Same.
pose proof(Ya7 s h hp r row Ready(proj1(proj1 Group row InRow))Same)as Id;subst row.
apply Diff;apply Keep;right;right;right;exists r,base,len;auto.
Qed.
End QbaL.

Module QbaM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qba8 QbaC QbaD QnH QJ QG Qc4 Qak Qok QbaA QbaB QbXJ QY Qj8 Qfb QZ QaX Qb4 QaF QQ QbP Qbm QaE Qcu QAt Qac QaI QN Qat.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QqG QbR5 QbaG QfY QbaJ Qi4 QbM Qav Qan Qae QaJ QiF QbaF QbWQ Qee.

Import QbaL Qto Qsf BBCopy Qaj QGU QeP.

Definition YgX0(s t:S):Prop:=
exists j,source_work YI YV s=Some j/\
(YbS s t j \/ ~YbS s t j/\exists pc(op:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w op)) /\
~YeJ(Ybm(Ya5 s)pc)op/\
List.In(w2n op)Yfw/\ ~ (160<=w2n op<=164)).

Lemma YgX1 input ctxt s0 k(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV s ->
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->w2n YG<=w2n bs ->Y8 s ->
Yd8 s ->log_ready s bs tx msg fence first ->
(forall v,~YgCk s v) ->
(forall e,YF s e ->Yad s e) ->
evaluate(YV,s)=(None,t) ->
((Yvv s msg bs/\~Yvv t msg bs) \/YgOQ s t tx) ->
YgWj s t ->YgX0 s t.
Proof.
intros D start Site M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &Prefix&_)
R Order Sponge Arena Copy Logs Ranges Buf Run Bad(j&W&Cases).
exists j;split;[exact W|].
destruct(classic(YbS s t j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
destruct Cases as[Done|(pc&op&Pc&Fetch&Other)];[contradiction|].
exists pc,op;refine(conj Pc(conj Fetch(conj Other _))).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YnJ s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybm(Ya5 s)pc)in*.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&Tx&Fence&Msg&Bound&Bs&_).
change(w2n Yz)with scratchStart in Max.
pose proof(YlR _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
assert(NotLog:~(160<=w2n op<=164)).
{ intro Range.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YgWz start en u t root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log builder msg fence first
M0 Dispatch Range Fetch M Nest Xs(Buf ev Ev)Arena Copy(YzE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl R)
(Ysy s en bs tx msg fence first ev eq_refl(Logs ev Ev))Call End)as(Target&Marks).
destruct Bad as[(Before&After)|Damage];[exact(After(Target Before))|apply Marks].
destruct Damage as(spec&h&r&stop&broken&Kind0&H&Slot&Tr&Rest).
exists spec,h,r,stop,broken;refine(conj Kind0(conj H(conj Slot(conj _ Rest)))).
exact(Yep s en h r Tr eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
split;[|exact NotLog].
apply NNPP;intro Excluded.
assert(Kind:(w2n op=64 \/w2n op=92) \/Ykf op \/Ymr s(w2n op)).
{ apply NNPP;intro No.
assert(Case:YHk(w2n op))by(exact(YgCu _ op(fun A=>No(or_intror(or_introl A)))
(fun B=>No(or_introl(or_introl B)))(fun T=>No(or_introl(or_intror T)))Other)).
destruct(YgFi s _(fun B=>No(or_intror(or_intror B)))Case)as[Writers|(_&Fail)].
- exact(Excluded Writers).
- exact(Ranges _ Fail). }
assert(Fields:YgWo en u ev tx).
{ destruct Kind as[Lookup|Rest].
{ exact(YgWs input ctxt s0 k en u root stack ev rec tail l(w2n op)bs tx msg fence first
D Dispatch Lookup Fetch M Nest Xs(Yko s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))
(owned_packet_frame s en _ _ _ _ _ eq_refl Prefix)Call). }
apply(YgWq en u ev bs tx ltac:(lia)).
destruct Rest as[Ar|Mem].
- exact(YgWp input ctxt s0 k en u root stack ev rec tail l op bs D
Dispatch Ar Fetch Bs ltac:(lia)Nest Xs Call).
- destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
exact(YgWx input ctxt s0 k en u ev rec op bs hp D Dispatch Mem Fetch Ptr Max Sponge M Arena(Buf ev Ev)Fe Gap(proj1 Xs)Call). }
destruct Fields as(Active&Low&High).
assert(Keep:YgWo s t ev tx).
{ split;[change(YF(Yl t)ev);rewrite End;exact Active|].
split.
- intros h H MaxH a L U;rewrite(f_equal memory End:memory t=memory u);exact(Low h H MaxH a L U).
- intros a A;rewrite(f_equal memory End:memory t=memory u);exact(High a A). }
destruct(YgWr s t ev bs pl rows n bo arr tx log builder msg fence first R Order Ev Keep)as(Target&Marks).
destruct Bad as[(Before&After)|Damage];[exact(After(Target Before))|exact(Marks Damage)].
Qed.
End QbaM.

Module QbaN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbY4 QMM QbSC QT QU QeZ Qd3 QVE Qan QaJ Qaj QaU QgF QqH QdH QQ Qa8 QbP Qbm Qfv Qab Qai QaE QJ QaV Qac Qag Qiu Qaa QN QGL QG Qat QkM Qgy.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.

Theorem YgX2 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YlN ev rec addr ->YeC ev rec addr ->YLE ev addr ->w2n rec<=w2n addr ->
cellP s ev rec addr(memory s addr) ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YAT)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=Ya0 s(n2w op)).
pose proof(YiO _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YtW op))h ->
Yl h=Yl s ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yy _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct YyA as(Cc&Ka&Kc).
exact(YgT0 false input ctxt s0 k _ Yj1 YCl h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct YyA as(Cc&Ka&Kc).
exact(YgT0 false input ctxt s0 k _ Yj1 QjA.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(YgT0 true input ctxt s0 k _ YBo size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main sys en z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 Ms)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yy _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main sys en z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 Ms)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yy _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QbaN.

Module QbaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QWf QbaN QY QT Qfb Qan QaJ QZ QaF QbM Qaj QQ QbT Qa8 QbP Qbm Qai QJ QN QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Lemma YgX3 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yd8 s ->Yad s ev ->Y8 s ->
eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->
YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main Kind Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Live as(N&J& ((Ev&Cur&Empty&St) &L) &Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(YcD s ev rec Sx)as Rec.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(YuG s ev Buf Arena(Copy ev Ev))as(H32&_&_&Align&_).
assert(Price:exists code,YRg code=(n2w op:word 64)).
{ destruct Kind as[->|[->| ->]];[exists ReadBalance|exists ReadHash|exists ReadSize];reflexivity. }
destruct Price as(code&Id).
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(YgG9 code input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D M Sys Site Time Copy Buf Live Floor U P ltac:(now rewrite Id)Call Low(ex_intro _ _(conj H32 Align)))as(((New&_) &Obs) &_).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yq in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yj.
refine(YgX2 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _
D Kind Sys Site U P Time Floor Order N Rec J Ix L _ _ _ _(conj Sx(conj _ eq_refl))Fetch Call).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- destruct St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&_).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;rewrite Off by lia;lia.
Qed.
End QbaO.

Module QbaP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy QbaO Qok QbXJ QY QT Qan QaJ Qc4 QaX Qb4 Qak QaF QbM QwN Qpd QQ Qbm Qai QaE QqG QnH QJ Qac Qaa QN QG Qat Qav.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Definition YgX4(s t:S)msg:Prop:=
forall j pc(op:word 8),source_work YI YV s=Some j ->
~YbS s t j ->eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w op)) ->
w2n op=49 \/w2n op=63 \/w2n op=59 ->
(exists ev,YF s ev/\Yj s ev 112=panSem.Word msg/\
YF t ev/\Yj t ev 112=panSem.Word msg) /\
Yj t msg 32<>Yj s msg 32.

Lemma YgX5 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YV s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YeM bs pl rows n bo arr tx log builder msg fence first s ->
Y8 s ->Yd8 s ->(forall e,YF s e ->Yad s e) ->
evaluate(YV,s)=(None,t) ->
Yvv s msg bs ->~Yvv t msg bs ->YgX4 s t msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)
Joint Arena Copy Buf Run Located Bad j pc op W Non Pc Fetch Kind.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YnJ s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybm(Ya5 s)pc)in*.
pose proof(YlR _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(Ypn bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YF s child)in E';unfold YF in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k en bs tx D(Yn _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
destruct(YgX3 input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order
(conj Nest(conj(conj Xs(conj(Yko s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))(conj(conj(proj1 Live)L)Ix)))
Copy(Buf ev Ev)Arena Fetch Call)as(New&Ptr&High).
assert(Et:YF t ev)by(change(YF(Yl t)ev);rewrite End;exact New).
assert(Keep:Yj t ev 112=Yj s ev 112)by(unfold Yj;rewrite(f_equal memory End:memory t=memory u);exact Ptr).
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
assert(Diff:Yj t pm 32<>Yj s pm 32).
{ intro Same;apply Bad;intros child Act.
unfold YF in Act,Et;rewrite Et in Act;injection Act as<-.
exists pm,addr;exact(conj(eq_trans Keep Slot)(conj(eq_trans Same Field)(conj Key Place))). }
destruct Place as[->|Above].
- split;[exists ev;rewrite Keep;auto|exact Diff].
- exfalso;apply Diff;unfold Yj;rewrite(f_equal memory End:memory t=memory u);exact(High _ Above).
Qed.
End QbaP.

Module QbaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QIF QbaM QbWQ Qok Qba6 QbaP QT Qan QaJ Qc4 QaX Qb4 Qak QaF QwN Qpd QQ Qbm Qai QaE QqG QnH QJ Qaa QN QG Qat.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition YgX6(s t:S):Prop:=
exists j pc(op:word 8),source_work YI YV s=Some j/\
~YbS s t j/\eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w op)) /\
(w2n op=49 \/w2n op=63 \/w2n op=59).

Definition YgX7(s t:S):Prop:=YgX0 s t/\~YgX6 s t.




Lemma YgX8(s t:S)tx msg:
YgX0 s t ->YgX4 s t msg ->
(YgX6 s t ->Yfu s t tx msg) ->YgX7 s t.
Proof.
intros Res Root Keep;split;[exact Res|intro Hit].
pose proof(proj1(Keep Hit))as Same.
destruct Hit as(j&pc&op&W&Non&Pc&Fetch&Kind).
exact(proj2(Root j pc op W Non Pc Fetch ltac:(tauto))Same).
Qed.

Lemma YgX9 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YV s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YeM bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(YV,s)=(None,t) ->
YgX6 s t ->Yfu s t tx msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)
Joint Run(j&pc&op&W&Non&Pc&Fetch&Kind).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YnJ s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybm(Ya5 s)pc)in*.
pose proof(YlR _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(Ypn bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YF s child)in E';unfold YF in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k en bs tx D(Yn _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
pose proof(YgWa input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order Nest Lo
(conj Xs(conj(Yko s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))Ix L Fetch Call)as Effect.
exact(YgB s en t tx msg(Ygy s en tx msg eq_refl)
(YgB en u t tx msg(proj2 Effect) (Ygy u t tx msg End))).
Qed.
End QbaQ.

Module QbaR.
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
Import QbXc QbZw QT QU QeZ Qd3 QaJ Qap QaF QaU QgF QQ Qbm QaE QJ Qac Qag Qoy Qiu QN QGL Qat Qgy.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma YgXA {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:
List.In op YAT ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
YeC ev rec addr ->
let Q:=YGf bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start(Yh(YtW op))h ->
Yl h=Yl a ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
Q y/\cellP y ev rec addr(memory a addr)) ->
evaluate(YA,a)=(None,out) ->Q out/\YF out ev/\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x/\cellP x ev rec addr(memory a addr) ->Q y/\cellP y ev rec addr(memory a addr)).
{ intros x y SF(I&St);split;[exact(YgWJ bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _(f_equal(@Yy _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z/\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(I& ((E&_) &_) &_&Same).
exact(conj(YgWJ bs pl rows n bo arr tx log builder msg fence first a z(set_locals(locals a)z)eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz& ((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
destruct(YnI entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv&Keep).
split.
2:{ split.
- unfold YF;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(YgWJ bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(YgWK bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros loc Hi;apply Words;lia.
Qed.
End QbaR.

Module QbaS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeo Q0R Qe2 QY QT QU Qnk QZ Qap QaF QaU Qbq QQ Qbm QeF QJ Qac QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
 
Theorem YgXB {F} root(start s t:state 64 F)ev msg target r
(P:state 64 F->Prop):
reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->
(forall x,P x ->YF x ev) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall stmt x y o fuel,Yef(effect_function YcH fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaW o ->P y) ->
(forall en z v,reached root start(Yh guestFn_get_account)en ->
Ya en(strlit "addr")target ->P en ->
evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytq,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase Ytq s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase Ytq s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YQ _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yj mid ev 112=Word msg).
{ unfold Yj;rewrite(Y8X s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid msg 32=Word target).
{ unfold Yj;rewrite(Y8X s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHy]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHy])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(Yfau mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHy](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YQ _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(YhN(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbaS.

Module QbaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbEq QbXc QkP QbY4 QHK QbZw QbaS QY QT Qke Qan Qaj Qn5 Qm5 QgL QaU QgF QqH QdH QdX QQ Qa8 QbP Qfv Qab Qai QJ QaV Qag Qaa QN QkE QG QkM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem YgXC input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
YcL bs target ->
YlN ev rec addr ->w2n rec<=w2n addr ->
let P:=fun s=>cellP s ev rec addr(memory h addr) /\
YGf bs pl rows n bo arr tx log builder msg fence first h s/\rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Cl High P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YgXB body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cell&Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cellP_data x y ev rec addr _(f_equal(@Yy _)F)Cell)|].
split;[exact(YgWJ bs pl rows n bo arr tx log builder msg fence first h x y F Rows)|].
exact(conj(Yji x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjU x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yil x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cell&Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Y1v stmt x y ev rec fuel o addr _ Check Mx Fr Gap Cl Cell Call Flow)|].
split;[exact(YgWM bs pl rows n bo arr tx log builder msg fence first stmt h x y ev rec fuel o Check Mx Fr St Call Flow Rows)|].
exact(conj(Ytc x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(Ysc stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cell&Rows&J&Ix&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yd5 en bs tx target).
{ destruct TK as[Lo|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
pose proof(proj2(Y6y input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key))as Keep.
split;[exact(YNt en z ev rec addr _ Fr Gap High Cell(proj1(proj1 Jz))Keep)|].
split.
{ refine(Y1M bs pl rows n bo arr tx log builder msg fence first h en z Rows _).
exact(YgRn input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor target Kp Kb Key(proj1 Rows)). }
split.
+exact Jz.
+exact(Yfas input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QbaT.

Module QbaU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbXc QbVz QbaR QbaT QY QT Qd3 Qan QaJ QZ QaF Qaj QgF QqH QdH QQ Qa8 QbP Qfv Qab Qai QJ Qag Qaa QN QG QkM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem YgXD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
Yyc s ev msg bs ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
YGf bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t x=memory s x.
Proof.
intros D start main body Sys At U V Time Floor Order N(cm&target&C&Target&TK&Place)Lo J Ix L Fetch Call x Where.
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 L)as(hp&_&_&_&_&_&Top&_&_&_&Msg&Bound&_).
change(w2n hp<=scratchStart)in Top;lia. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof(proj1(proj1 J))as Sx.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlN ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
refine(YgXA main sys s t ev rec 71 x bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Gap Lo Hd _ Call).
intros h y r Site Eq Run Good.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YgRi bs pl rows n bo arr tx log builder msg fence first h h(proj1 Lh)eq_refl)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(Chx:cellP h ev rec x(memory h x))by(rewrite Mem;exact(cellP_data s h ev rec x _(f_equal(@Yy _)Eq)Cell)).
destruct(YgXC input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b x
D Sys Site U V Time Floor Order N Lim Ch Th TK Cls ltac:(lia)
(conj Chx(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))))Run Good)as(Cy&By&Jy&_).
rewrite Mem in Cy.
exact(conj(Y1M bs pl rows n bo arr tx log builder msg fence first s h y(YgRi bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)By)Cy).
Qed.
End QbaU.

Module QbaV.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.





 
Lemma YgXE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->(forall spec,call_mark spec ->record_offset sp<>record_offset spec) ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Yfu s t tx msg.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
Post Sp Off Field M T Body.
destruct(Ybl _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YU b len c k) ->
YB b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yav(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ykj s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(Yfg _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(YvG s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YB,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
refine(YgOT s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya7 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yx item<>Yx q).
{ rewrite map_app in ND;pose proof(proj1(YOz _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yf56 s tx _ _ Tx(proj2(YOz _ _ Dist))sp spec _ _ Sp Member(Off spec Kind)Sl(proj1 Binding)). }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma YgXF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp next:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->w2n log+YJ<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->YQA s t hp next log ->
Yfu s t tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&TF&FM&MF&FH&_&_&_&Tx&_&Group&_)Post Hp After D B W.
unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
refine(YgOT s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya7 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(proj2(proj1 Group q I)log YJ b len Own Seg)as Apart.
unfold YB in Cell;unfold YU in Apart;apply W;lia.
Qed.
End QbaV.

Module QbaW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QkP QbMh QVS Qar QY QT Q1X QU QLH QrX QrP QZ QaC QgO QkU QQ QgD Qab Qbs QJ Qac Qb9 Qb2w Qb85 QbL0 QiX QiH QajC QmS QaR QN Qaq Qas QG Qaz QaQ Qad QeP Qcp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YVC {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first owns.
Proof.
intros Eq Rt.
apply(YiS s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(Yl t)a=memory s a);now rewrite Eq.
Qed.

Lemma YgXG {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns:
mapped s ->Y7 s bs tx msg fence first owns ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
owns log YJ ->
YtQ s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx 64=Word tab ->
globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->YQA s en hp top log ->
Y7 en bs tx msg fence first owns/\Yo en top/\Yj en tx 64=Word tab/\exists r,Yx r=tab/\YaP en top r.
Proof.
intros M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Yc0 s hp h H Ptr)as Eq;subst h.
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YU4 s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YWL en hp top r);[|exact(proj1 Span)].
apply(Yep s en hp r Tr De Be).
intros b len a Seg C.
pose proof(YiI s hp r b len Tr Seg).
pose proof(Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YU in*;lia.
Qed.

Theorem YgXH {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s/\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->YeP s t bs tx msg fence first.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:Y7 s bs tx msg fence first owns)by exact(Yqu s bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(Own:owns log YJ)by(right;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDf QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgXG s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
assert(Buf:owns(YE bs)64)by(right;left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity).
destruct(Yf2q en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YE bs)value rv owns
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (Yfxg en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)
Se Te Ke Ve Ev)as(Pfin&_).
exact(YVC fin t bs tx msg fence first owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfsW QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YU4 s t bs tx msg fence first hp hp owns log Pair H _ Al(conj(N.le_refl _)Lim)Before After Own _ _ Dom Byte _).
*unfold Yo;rewrite Glob;exact H.
*now rewrite Glob.
*now rewrite Glob.
*intros a _ _;now rewrite Mem.
+destruct(YgXG s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
apply(YVC fin t bs tx msg fence first owns Ft).
refine(proj1(Yf2D en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields
(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _)).
intros _ h q _((_&Field) &_)Ready;change(Yj en tx 64=Word(Yx q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Ya7 en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End QbaW.

Module QbaX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QIF QbZz QbaV QbaW Qar QY QT QU QrP QaC QQ Qab QJ Qgr QbL0 QiX QaI QN QG Qaz QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgXI {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s/\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yfu s t tx msg.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDf QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgXG s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(YgB s en t tx msg
(YgXF s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(YgB en fin t tx msg _(Ygy fin t tx msg Ft)).
refine(YgXE en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen(Ycl t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)
ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfsW QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YgWP s t tx msg Same Dom Byte).
+destruct(YgXG s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(YgB s en t tx msg
(YgXF s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(YgB en fin t tx msg _(Ygy fin t tx msg Ft)).
refine(YgXE en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen(Ycl t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)
ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QbaX.

Module QbaY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QIF QDI QbaX QbMs Qar QU QIz Qvz QrP Qh3 QaC QQ QiA Qaf Qao QbL6 QJ Qgr QaI QN QG Qaz Qay Qamn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem YgXJ {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=Yfy2::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->Yfu u t tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXU u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy1 u f Yfy2 rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(YgB u en _ tx msg(Ygy u en tx msg eq_refl)_).
refine(YgB en z _ tx msg _(Ygy z(empty_locals(set_locals(locals u)z))tx msg eq_refl)).
refine(YgXI start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycl(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiA.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXW)as ->.
destruct(Yfsc false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXX)as ->.
right;exact(conj Visit Body).
Qed.
End QbaY.

Module QbaZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbJ Qbg QaB QIF QbZ3 QDI QbMu QbHl QbEg QbaY QdZ Qar QT QU QtB QdI QrX QrP Qmy Qh3 QaC QQ Qa8 Qaw Qab QE9 QiA QJ Qgr Qaa QaI QN Qa2 QG Qaz Qby QFg Qad Qae Qzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem YgXK {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yz4 e ->
Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->Yfu e t tx msg.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YEN in Hi;lia).
cbn[Yz4 Yh guestFn_set_transient_storage body]in Run.
destruct(Ywr Yz4 e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh3.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXa)as ->.
destruct(Yjp(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YEU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbQ 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YEa e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YgV7 e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-Yfu _ ?last _ _=>
pose proof(Ycl last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(YgB e t2 last tx msg _(Ygy t2 last tx msg eq_refl))end.
destruct(YfiN _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(YgB e x2 t2 tx msg Pair2 _).
exact(YgXJ start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdT(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8r _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnF in D.
injection D as<-;injection E as<-;apply YeN3;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yww x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-Yfu _ ?last _ _=>
pose proof(Ycl last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(YgB e t4 last tx msg _(Ygy t4 last tx msg eq_refl))end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(YgB e x2 t4 tx msg Pair2 _).
refine(YgB x2 x5 t4 tx msg _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(YgOU x2 x5 bs pl rows n bo arr tx log builder msg fence first h RM2 RM5 _(eq_trans D5 D4') (eq_trans B5 B4) (fun a _=>Keep a)).
unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YgXJ start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbaZ.

Module Qbaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QiV Qeo Qbg QbXc QbY4 QIF QbMy Qxf QOu QbMw QbZw QDI QbHk QbaZ QbMv QbHn QbNQ QbHm Qar QY QT Qa3 QAT QrP QZ Qap QFs Qh3 QaC QaU QgF Qoo QQ Qa8 QCY Qe8 Qab QdW QiA QJ Qag QhT Qb4z Qaa QN Qaq QvN Qa2 QG QEo QkM Qaz Qby Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgXL {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab) ->
scratchStart<=w2n rec ->(YlN ev rec addr/\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
YGf bs pl rows n bo arr tx log builder msg fence first h t/\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfzl bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\YGf bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Yfzl bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ exact(YgWL bs pl rows n bo arr tx log builder msg fence first h x y
(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x)))))PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(YyO x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
pose proof(YgRi bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(Y0G(Yh guestFn_op_tstore)h P Move YKl _ M tstore_checked r t
(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDi _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(YgWK bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YB6 _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(Yww x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YA3 f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbQ 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(YfyD x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof(YfyD x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)
as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(proj1 PairX)as(top&_&_&_&Ptr&_).
refine(Y1M bs pl rows n bo arr tx log builder msg fence first h x z PairX
(YgRj bs pl rows n bo arr tx log builder msg fence first x z top(proj1 PairX)RMz Ptr D B _)).
intros;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YNt x z ev rec addr _ Fr Gap(proj2 Clear)Current
(YJf x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXj h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YNt x z ev rec addr _ Fr Gap(proj2 Clear)Current
(YJf x z ev rec Fr Gap(YfiL x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvN.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(Yfy5 start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiA.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzm bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Y1M bs pl rows n bo arr tx log builder msg fence first h x z PairX(conj RMz _)).
refine(YgB x en z tx msg(Ygy x en tx msg eq_refl)_).
exact(YgXK start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiA.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk)So
(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qbaa.

Module Qbab.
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
Import QbXc QbaR QDI Qbaa Qar QY QT Qah QT7 Qd3 QtM QRu QGW QayS QayR QAT QGa QrP QaJ QZ Qap QaF QayU QwN QaC Qawt QgF QQ Qbm Qab Qai Qcg Qaf Qc1 QJ Qag Qaa Q8O QN QG QkM QaQ Qee.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Theorem YgXM input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya3 s ev rec ->
YbY s tx ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->
(YlN ev rec addr/\w2n rec<=w2n addr) ->YeC ev rec addr ->cellP s ev rec addr(memory s addr) ->
YGf bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeYB input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJZ input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(YgXA main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhZ s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yy _)Eq)Cell)).
destruct(YgXL start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)
as(Reg&Cy).
split;[|now rewrite Mem in Cy].
exact(Y1M bs pl rows n bo arr tx log builder msg fence first s h y
(YgRi bs pl rows n bo arr tx log builder msg fence first s h R Eq)Reg).
Qed.

Theorem YgXN input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Y0X s ev rec ->
YbY s tx ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
YGf bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t x=memory s x.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call x Where.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlN ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgXM input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Fields Rows Fetch Call(conj Cls RxBound)Hd Cell).
Qed.
End Qbab.

Module Qbac.
Import QlK Qab Qcu QfY QbYy QHg Qto Qb7z Qtz QbZh QvS Qqp QbZo Qx2 QbVi QmF Qd0 QT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy QIF QbZv Qba7 QbaM QbWQ QbaQ Qok QbaU QDI QbXJ Qbab Qar QY QT Qau Qan QrP QaJ Qc4 QaX Qb4 Qak QaF QbM Qaj QwN QaC Qpd QqH QQ QbP Qbm Qai QaE QqG QnH QJ Qac Qaa QN QG Qat Qaz Qee Qav.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition YgXO(s:S)bs pl rows n bo arr tx log buf(address:word 64)msg fence first:Prop:=
exists head cell dir floor packet stop,
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s/\
w2n log<=w2n bo/\w2n bo+88<=w2n arr/\w2n log<=floor/\w2n tx+72<=w2n address.

Definition YgXP(s t:S):Prop:=
exists j pc(op:word 8),source_work YI YV s=Some j/\
~YbS s t j/\eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w op)) /\
(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255).

Lemma YgXQ input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log msg fence first buf address lo items kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YV s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YeM bs pl rows n bo arr tx log builder msg fence first s ->
Y8 s ->Yd8 s ->(forall e,YF s e ->Yad s e) ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
YbY s tx ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YgXO s bs pl rows n bo arr tx log buf address msg fence first ->
Ybz s msg ->Yga s tx ->
(forall e,YF s e ->YjH s bs tx msg fence first e) ->
evaluate(YV,s)=(None,t) ->
Yvv s msg bs ->YgXP s t ->Yfu s t tx msg/\Yvv t msg bs.
Proof.
intros D start main builder Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)
Joint Arena Copy Buf KeyGap After Fields Rows SP Nib Kpl PL Kglobal Layout Context85 Warm Marks ResLog Run Located(j&pc&op&W&Non&Pc&Fetch&Kind).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YnJ s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybm(Ya5 s)pc)in*.
pose proof(YlR _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(Ypn bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YF s child)in E';unfold YF in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k en bs tx D(Yn _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
assert(J:rj_inv en ev rec tail l bs tx msg fence first en).
{ exact(conj Xs(conj(Yko s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))). }
assert(Both:Yfu en u tx msg/\YF u ev/\Yj u ev 112=Yj en ev 112/\
(forall x,w2n ev+280<=w2n x ->memory u x=memory en x)).
{ destruct Kind as[Kind|[Kind|[Kind|[Kind|[Kind|Kind]]]]];rewrite Kind in Fetch.
- pose proof(YgXD input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Dispatch U P Time Floor Order Nest(Located ev Ev)Lo J Ix L Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_&Records) &Act&Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- split.
+exact(proj2(YgWc input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy(Buf ev Ev)Sys Dispatch U P Time Floor Order Nest Lo J Ix L Fetch Call)).
+exact(YgWI input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D KeyGap After Sys Dispatch U P Time Floor Order(conj Nest(conj J(conj(conj(proj1 Live)L)Ix)))
Copy(Buf ev Ev)Arena Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(YcN s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(pose proof(proj1 Order);lia)After eq_refl Rows)as Ren.
pose proof(YgXN input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M0(Qau.Yae guestAst _ s0 D)Sys Dispatch Cut U P After Fe Gap Lo(proj1 Xs)Fields Ren Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_&Records) &Act&Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YuG s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len&_&_&Mod&_).
exact(YgW6 input ctxt s0 k lower sys en u bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb
D M0(Qau.Yae guestAst _ s0 D)Sys Dispatch Time U P SP Nib Kpl PL Fr Sep
(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev)Fields Warm
(Y5x s en tx eq_refl eq_refl eq_refl Marks)Kglobal
(Yjb start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)
Fetch Call).
- destruct Context85 as(head&cell&dir&floor&packet&stop&Gs&O&BA&Low&Older).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YuG s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len&_&_&Mod&_).
pose proof(Ykc input ctxt s0 k sys _ s D Sys Site)as HandlerOrigin.
assert(LocalG:Ybr s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Gs)(conj(proj1(proj2 Gs))(fun _ _=>eq_refl))). }
exact(YgW0 input ctxt s0 k lower sys s en u bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M0(Qau.Yae guestAst _ s0 D)Sys Dispatch Time U P SP Nib HandlerOrigin Kpl PL Fr Sep
(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev)
(Ycn s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl LocalG)
KeyGap After O BA Low Older(Y5x s en tx eq_refl eq_refl eq_refl Marks)Kglobal
(Yjb start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)
Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
exact(YgV0 input ctxt s0 k main sys en u start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P(path_mapped _ _ _ _ M0 Sys)Dispatch Fetch
(conj Nest(conj J(conj(conj(proj1 Live)L)Ix))) (Located ev Ev)Order Floor Time
(Yjb start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)
(Y7I msg tx s en eq_refl(conj Warm Fields))
(Y5x s en tx eq_refl eq_refl eq_refl Marks)
(Ysy s en bs tx msg fence first ev eq_refl(ResLog ev Ev))Call). }
destruct Both as(Records&Act&Slot&High).
pose proof(YgB s en t tx msg(Ygy s en tx msg eq_refl)
(YgB en u t tx msg Records(Ygy u t tx msg End)))as R.
split;[exact R|].
assert(Et:YF t ev)by(change(YF(Yl t)ev);rewrite End;exact Act).
intros child Active;unfold YF in Active,Et;rewrite Et in Active;injection Active as<-.
destruct(Located ev Ev)as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;split;[unfold Yj in Slot|-*;rewrite(f_equal memory End:memory t=memory u),Slot;exact Ptr|].
split;[|exact(conj Key Place)].
destruct Place as[->|Above];[rewrite(proj1 R);exact Field|].
unfold Yj;rewrite(f_equal memory End:memory t=memory u),(High _ Above);exact Field.
Qed.

 
Definition YgXR(s t:S):Prop:=
exists j,source_work YI YV s=Some j/\
(YbS s t j \/ ~YbS s t j/\exists pc(op:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w op)) /\
~YeJ(Ybm(Ya5 s)pc)op/\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250)).

Lemma YgXS s t:
YgX7 s t ->~YgXP s t ->YgXR s t.
Proof.
intros((j&Work& [Clean|(Non&pc&op&Pc&Fetch&Price&Writer&NoLog)]) &NoRead)NoLocal.
- exists j;split;[exact Work|now left].
- exists j;split;[exact Work|right;split;[exact Non|]].
exists pc,op;refine(conj Pc(conj Fetch(conj Price _))).
assert(A:~(w2n op=49 \/w2n op=63 \/w2n op=59)).
{ intro H;apply NoRead;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
assert(B:~(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255)).
{ intro H;apply NoLocal;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
cbn[Yfw List.In]in Writer;lia.
Qed.
End Qbac.

Module Qbad.
Import QbXK QbXJ Qad QIF.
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
Import Qdh QU QbR4 Qbac QhB Qd1 QT QaX Qc4 QaJ Qb4 QwA Qcx Qh0 Qak QaF Qa4 QQ Qcm Qbm Qab QaD Qcu Qa0 Qac QnH QJ QN QAM Qat Qbe Qpk QmT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YgXT(s t:S)tx msg bs:Prop:=
exists mid fin ep en z,
reached YV s Ybv mid/\Yl mid=Yl s/\
Ya mid(strlit "done")(n2w 1) /\evaluate(Ybv,mid)=(None,fin) /\
Yl t=Yl fin/\clock t=clock fin/\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep YkW=Some(ValWord(n2w 0)) /\
reached Ybv mid YfL ep/\evaluate(YfL,ep)=(None,fin) /\
Yl en=Yl ep/\reached YfL ep Qcx.finish_body en/\
Yfu s en tx msg/\Yfu z t tx msg/\
(Yvv z msg bs ->Yvv t msg bs) /\
((exists rv,evaluate(Qcx.finish_body,en)=(Some(panSem.Return rv),z) /\Yl fin=Yl z) \/
(exists exn,evaluate(Qcx.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,Yl h=Yl z/\evaluate(Yw5,h)=(None,u) /\Yl fin=Yl u)).

Definition YTB(s t:S):Prop:=
exists pc(op:word 8)u,let en:=Ybm(Ya5 s)pc in
eval s(Yba(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\
~YeJ en op/\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250) /\
reached YV s YA en/\evaluate(YA,en)=(None,u) /\
Yl t=Yl u.

Theorem YgXU(s t:S)tx msg bs:
mapped s ->evaluate(YV,s)=(None,t) ->Yao Yar t=true ->
(forall mid ep,Yl mid=Yl s ->evaluate(epilogue_call,mid)=(None,ep) ->Yfu mid ep tx msg) ->
Ycj t ->
(exists hp,Yo t hp/\w2n hp<=scratchStart/\w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp) ->
YgXR s t ->YgXT s t tx msg bs \/YTB s t.
Proof.
intros M Run Again Restore Stack Heap(j&W& [(mid&fin&k&Select&Done&Frame&Finish&_&End&_)|
(Non&pc&op&Pc&Fetch&Price&Kind)]).
- left.
pose proof(reached_root YV s)as Iter.
destruct(YbMQ _ _ _ _ _ _ _ _ Iter Run)as(x&y& [= <-] &Sq&Body&Final).
destruct(Ya4 _ _ _ _ Body)as(m&A&B).
change(evaluate(YfU,Ya5 s)=(None,m))in A.
rewrite Select in A;injection A as<-.
change(evaluate(Ybv,mid)=(None,y))in B.
rewrite Finish in B;injection B as<-.
assert(Site:reached YV s Ybv mid).
{ eapply reached_child;[exact Sq|apply seq_right_run;exact Select]. }
assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Final in Again;destruct(YeQ _ Again)as(ww&Test&Pos&_).
pose proof(YcJ s fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
destruct(Yevo mid fin Done Finish)as(ep&_&Epi& [(Stop&_)|(Test&At&Arm)]);[contradiction|].
pose proof(YQ _ _ _ _ Epi(path_mapped _ _ _ _ M Site))as Me.
destruct(YgAe ep fin Me Arm)as(en&z&Same&Visit&Exit).
pose proof(YgB s mid en tx msg(Ygy s mid tx msg Frame)
(YgB mid ep en tx msg(Restore mid ep Frame Epi)(Ygy ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:Yfu z t tx msg/\ (Yvv z msg bs ->Yvv t msg bs)).
{ destruct Exit as[(v&R&Eq)|(ex&R&h&u&H&Catch&U)].
- apply(YgQy z t tx msg bs(YQ _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YgQy z t tx msg bs(YQ _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final)
(conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
- right.
destruct(YnJ s t j(proj1 M)Run W)as[Clean|(q&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
exists pc,op,u;exact(conj Pc(conj Fetch(conj Price(conj Kind(conj
(YlR _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W Non Pc)(conj Call End)))))).
Qed.
End Qbad.

Module Qbae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QaI Qb9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QkU QaC Qth Qb4H Qxs QaR Qbt Qb8D Qb8f QtN QbQA QnZ Qb4D QSD Qd1 QQ QaA Qb4C QN Qac.
Local Opaque evaluate Yi.
Import QbEj QrP QbNA Ql7 QcM Qjg Qar Qb6 Qw3 Qx2 QbNV Qqp QaS QQ Qah Qm1.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R:= (fun s prior=>Yrl s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Local Abbreviation Rows:= (fun s L=>Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Lemma YgXV prior:
R y prior ->YQP lo prior ->
exists L,Rows y L/\ (forall r,List.In r L ->Yf1 prior(Yx r)).
Proof.
intros State Floor.
pose proof State as(rn&rows0&Key&Cap&Dir&Hist&RM&OH&Ext&Cover).
destruct(Yfah prior rows0)as(L&I).
exists L;split.
2:{ intros q InL;exact(proj2(proj1(I q)InL)). }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+intros q Hit;exact(Each q(Sub q Hit)).
+intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.

Lemma YgXW prior:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YS bs pl rows n bo arr tx log builder fence first log YJ ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
evaluate(epilogue_call,x)=(None,y) ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Run Rm.
destruct(Y9k x y(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YIL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YIL w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YIL x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YetO e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.

Lemma YgXX prior owns b len:
R x prior ->Y7 x bs tx msg fence first owns ->owns b len ->
YIr x y log ->
(forall h q,Yo x h ->Ybe x h q ->Yf1 prior(Yx q) ->
forall c k,YZ q c k ->YU b len c k) ->
(forall a,YB b len a ->memory y a=memory x a) /\
(forall h q,Yo y h ->Ybe y h q ->Yf1 prior(Yx q) ->
forall c k,YZ q c k ->YU b len c k).
Proof.
intros Rm Rt O Pass Clear.
assert(Sep:YFk x tx log b len).
{ intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ d m S).
}
pose proof(Yf3w x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(Yf1 prior)Rm Rt O Sep(fun _ T=>T)Clear)as G.
destruct Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
destruct(Pass b len _ Lo Size FitAll G)as(Next&Keep).
split;[exact Keep|]. intros hp r;exact(Yf3y y log b len _ hp r Next).
Qed.
End Replay.

Import QhF QV5 QcL.
Import Parameters.
Theorem YgXY {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->
evaluate(epilogue_call,x)=(None,y) ->Yj4 x y ->YIr x y log ->
Yb6 x y bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\
exists ws item,YaC x ws item/\YaC y ws item/\Ykl pl bs msg item.
Proof.
intros M Low Before After Ord Run(_&_&Dom&Mono)Pass Preserve
(ws&item&L&Work&PW&Placed&Loc&C&Gap&prior& (rn&State) &Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YEF x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:Yrl x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YJ)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YgXW x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Reg Before After Run Rx)as Ry.
destruct(YgXV y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/YnP ws item b len ->
(forall a,YB b len a ->memory y a=memory x a) /\
(forall top r,Yo y top ->Ybe y top r ->Yf1 prior(Yx r) ->
forall c k,YZ r c k ->YU b len c k)).
{ intros b len O.
refine(YgXX x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Ya7 x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YU in*;tauto. }
assert(New:YaC y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(Yis x y hp stop ws item Cache Grow _ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YB,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YO2 y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YU in*;tauto.
Qed.
End Qbae.

Module Qbaf.
Import Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qir QcM QbSN Qo3 QlT Qrf QsA Qar QT QoR Qd1 Qah QIe QU QT7 QaJ QaX Qbe Qap Qb4 Qps QbB Qd5 Qa4 QQ Qwb QaL Qcm Qab QaD Qcu Qcg Qaf QJ Qcd Qac Qse Qb5Q Qaa Q8O QN Qaq QG Qad QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import QbR8 QAt Qw3 Qx2 Qjg QDI Qb4I QaC Qj8 QCs.

Import QhB Qay QeZ Qf4 QbF Qcu QN QQ Qoy Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QvS QbR QaF Qb4D Qxs QpV Qar QaC QdB QbVi.
Lemma YgXZ {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->Ycj t ->evaluate(Yw5,s)=(None,t) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Ms Stack Run Storage.
destruct(YbC _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ymy,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Ytt en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
assert(J:forall key,List.In key Qb4I.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ymy,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(Yjb start u(set_locals(locals s)u)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl).
destruct(Yjb start s en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Storage)
as(ws&item&Ls&Work&PW&Placed&Loc&Cx&SepL&Rows).
clear A. pose proof Cx as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory en a)by(intros;apply Words;change(w2n Yz)with scratchStart in Max;lia).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yo u hp)by(unfold Yo;rewrite Keys;[exact H|unfold Yiy,YlS;cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhb en u ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cx Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(Yww en u hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;unfold Yiy,YlS;cbn;tauto|apply Keys;unfold Yiy,YlS;cbn;tauto|exact D|exact B|exact W]. }
split.
+exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(Yis en u hp hp ws item R(N.le_refl _)_ D B _).
*set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(strlit "ws")allow _(Ymy,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
*intros c len q Seg Fit;apply W.
pose proof(YkU en hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YqN en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
*apply Keys;unfold Yiy,YlS;cbn;tauto.
*apply Keys;unfold Yiy,YlS;cbn;tauto.
*intros q Cell;apply W;exact(Ys0 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.
End Qbaf.

Module Qbag.
Import Qac QU QaF QJ Qxx Qrj.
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
Import QN Qap QQ QaO Qb8 Qpd Qn5 QbM QvS QwY Qar QbNi Qd8 QY QT QbQs Q99 QbQt QOb QcZ QJN Qcx QeN QfN QUL Qcg Qb7x Q6O Qoy QdB QbR.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbVj Qx2 QaC Qpt Qm0.
Theorem YgXa {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Ya3 s child rec ->YiQ s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->YTU s parent ->YH parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybg s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ycp s bs tx msg fence first[(parent,previous)] ->Yct s parent previous ->
YIA s parent bs pl rows n bo arr tx log builder msg fence first ->Yuu s parent fence ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->C s ->
(forall u,Yl u=Yl(Yfj s parent previous) ->
reached finish_body s Yd4 u ->YF u parent ->Ya u(strlit "kind")kind ->
Ya u(strlit "child")child ->Ya u(strlit "msg")message ->mapped u ->G u ->C u ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->Ycp u bs tx msg fence first[(parent,previous)] ->
Yct u parent previous ->Yuu u parent fence ->
forall p v o,(p=Yjx \/p=Yk0) ->reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->C v) ->C t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
intros Layout Before After Cs Arms.
refine(YgMw initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After
s t child rec parent previous kind message result M Cs Stack Link Kind Fr Flow Run _).
intros u Frame At Ev Ki Ch Ms Off Size Mu Lu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yiy) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yiy,YlS in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yu4;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yed u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YPw s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiL s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous));unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycp u bs tx msg fence first[(parent,previous)]).
{ eapply YfIc;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Yct u parent previous).
{ apply(Ynl s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yuu u parent fence)by(unfold Yuu,Yj;rewrite Mem;exact Floor).
pose proof(Y6D u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
split;[exact(Arms u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok)|].
intro Eq;subst o.
exact(YgAD head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm).
Qed.
End Qbag.

Module Qbah.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcM Qb4I Qw3 QDI Qx2 QbVj Qar QY QyU Qa3 QTp Q7n QBj QvX Qap QakF Qn5 QaC Qbq Qd5 QQ QTG Qxx Qhz Qrj QRK QbDZ QN Qaq QEo Qad Qbp QRh Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.


Import QcM Qb4I Qw3 QDI Qx2 QbVj Qar QY QyU Qa3 QTp Q7n QBj QvX Qap QakF Qn5 QaC Qbq Qd5 QQ QTG Qxx Qhz Qrj QRK QbDZ QN Qaq QEo Qad Qbp QRh Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcM Qb4I Qw3 QDI Qx2 QbVj Qar QY QyU Qa3 QTp Q7n QBj QvX Qap QakF Qn5 QaC Qbq Qd5 QQ QTG Qxx Qhz Qrj QRK QbDZ QN Qaq QEo Qad Qbp QRh Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section ReturnStorage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YgXb(a b:state 64 F)hp stop:
table_heap_frame a b hp stop ->
(forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
Layout a ->Layout b.
Proof.
intros Frame Keep(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
pose proof Frame as[Ptr Hb Align Span BG TG D B W].
pose proof C as((h&H&A&Cap&L&R) &KeyAway&BufAway&ptr&old&fresh&warm&Lay&Sep).
pose proof Lay as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in Ptr;rewrite H in Ptr;injection Ptr;auto).
assert(ptr=hp)by(unfold Yo in Ptr;rewrite P in Ptr;injection Ptr;auto).
subst h ptr.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhb a b ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(Yww a b hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Ls Rows Frame
(fun k I=>Keep k(or_intror I))Before After). }
split.
+exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj L _)))).
refine(Yis a b hp stop ws item R(proj1 Span)_ D B _).
*apply Keep;now left.
*intros c len q Seg Fit;apply W.
pose proof(YkU a hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists stop,old,fresh,warm;split;[|exact Sep].
refine(YqN a b bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Hb Align Span BG TG D B _).
intros q Cell;apply W;exact(Ys0 a bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay q Cell).
Qed.

Lemma YgXc(s t:state 64 F)ev rec:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(YoF,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YfTR s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgXb s t hp top _ _ Ls).
2:{ intros k I;refine(YbG k _(Ybx k 8)YoF _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgo s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yp5;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yz)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMq s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydg5 s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.

Theorem YgXd(s t:state 64 F)p ev rec r:
(p=YzQ \/p=Yt3) ->mapped s ->YH ev ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->Layout s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Layout t.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq YoF(Yza p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Ypr YoF(Yza p)s t r ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YgXc s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydgz s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaW r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ys5(Yza p)u t ev rec 1 r(Ydgi p Q)
Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
apply(YgMq start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t D B);[|exact Low|exact GU].
intros k I;refine(YbG k _(Ybx k 8)(Yza p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
End ReturnStorage.
End Qbah.

Module Qbai.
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
Import QaA Qb8i Qb8m Qb8D QhE Qb8 QT Qa3 QU QsF QrX QrP Qap QaC QQ QbDE QaE Qb9 Qb8A QN Qaq Qas Qat Qad Qbt.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Lemma YgXe {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L child bound account storage ret:
mapped s ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ya s(strlit "child")child ->YH child ->
YeT s bound child account storage ->Ybg s child msg ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Ch Fr Access Links Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(YaN YI(Yh guestFn_rollback_child_access)s)as(k&Work).
destruct(YfSY s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Work)
as(_&Own&Keep&_&hp&o&f&Initial&Cold).
pose proof Initial as(H&_&_&_&_&_&_&_&_&_&_&Bind&_&Gr0&_).
assert(Mutable:Yf4L s t tx hp).
{ intros off r I Slot R b len a Seg Cell.
destruct(YWa off I)as(spec&Tin&_&Eq);subst off.
destruct(Ybl s tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q(o++f))by(apply in_or_app;right;rewrite E;apply in_elt).
assert(q=r)by(apply(Ya7 s hp hp q r(proj1(proj1 Gr0 q(in_or_app _ _ _(or_introl Iq))))(proj1 R));congruence).
subst q;apply Cold;do 3 right;exists r,b,len;auto. }
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbG key _(Ybx key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys;exact H).
pose proof(N.le_refl(w2n hp))as Grow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp hp RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc0 t hp top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf2P t hp _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name _;apply Keys.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End Qbai.

Module Qbaj.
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
Import Qbai Ql7 QcM Qw3 Qx2 QbVi QbVj Qar QhE Qb8 QFZ QT Qa3 QU Qun QBj Qap QaF QaC QQ Qhz Qrj QbDE QaE Qac QN Qaq Qat Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.


Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YgXf(s t:state 64 F)child bound account storage ret:
mapped s ->Ya s(strlit "child")child ->YH child ->
YeT s bound child account storage ->Ybg s child msg ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Run(ws&item&L&Work&PW&Placed&Loc&C&Gap&Rows).
pose(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaN YI(Yh guestFn_rollback_child_access)s)as(k&Debit).
destruct(YfSY s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)
as(_&Own&Keep&_).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbG key _(Ybx key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
pose proof(proj1 C)as(_&_&_&_&Base&_);unfold sourceBase in Base.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;right;right;right;right;right;split;reflexivity.
+unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))Own).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(proj1 C)as(hp&H&A&Cap&Low&R).
exists hp;split;[unfold Yo;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(Yis s t hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
- exact(YgXe s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After Rows Ch Fr Access Links Run).
Qed.

Lemma YgXg(s t:state 64 F)child bound account storage:
mapped s ->Ya s(strlit "child")child ->YH child ->
YeT s bound child account storage ->Ybg s child msg ->
evaluate(YhR,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVp s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Move:forall a b:state 64 F,Yl b=Yl a ->Layout a ->Layout b).
{ intros a b;apply(Yjb start a b bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
apply(Move last(set_locals(locals s)last)eq_refl).
exact(YgXf en last child bound account storage ret M Name Fr
(Yit s en bound child account storage eq_refl Access)Links Body(Move s en eq_refl L)).
Qed.

Lemma YgXh(s t:state 64 F)ev:
mapped s ->YF s ev ->YH ev ->evaluate(YnE,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Ev Fr Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YgMq start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t D B).
- intros k I;refine(YbG k _(Ybx k 8)YnE _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
- intros a Bound;apply(YLr s t ev None(proj1 M)Ev Run).
intros i I;apply Yp5;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia].
Qed.
End Storage.
End Qbaj.

Module Qbak.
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
Import Qx2 Qbah Qbaj Qar QhE Qb8 QY QyU QU2 QU QBj QZ Qap QaF QbM Qn5 QaC Qpd QQ Qrj QaE QN Qat QUD Qcp QRh.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Theorem YgXi {F}(start s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YeM bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->
YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybg s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->C u ->
evaluate(Yjx,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->C t.
Proof.
intros builder C BL LT Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Cu Run Flow.
assert(Valid:Yyd u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Ypr YhR _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaN YI YhR u)as(k&W).
destruct(Yf8C s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(Ypr YUj _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Ypr Ypu _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgk a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7u a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YLr a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YeT u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeT;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(YhG s u bound x Mem Dom Be Ra)(conj(YhG s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgXg start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y M Name Fc Ru(Ynu s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YgXh start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
a c parent Ma Act Fr Account Ca)as Cc.
exact(YgXd start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
c t YzQ parent previous r(or_introl eq_refl)Mc Fr Ic FC Cc End Flow).
Qed.
End Qbak.

Module Qbal.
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
Import QbNi Q99 QU Qm0 QnZ Qap QfN Qn5 QRG QQ Qhz QPV Qy0 QUL Q9K QeN QN Qb9p Q87 QLD.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YgXj {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycp u bs tx msg fence first frames ->List.In(parent,previous)frames ->Yct u parent previous ->
mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->Yuu u parent fence ->
forall hp old fresh warm,YV5 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
evaluate(Ydd,u)=(None,t) ->
forall q, (Yg0h bs tx msg((old++fresh)++warm)parent fence q \/
(w2n q+8<=w2n hp/\forall b len,YcI u parent b len ->w2n q+8<=w2n b \/w2n b+len<=w2n q)) ->
memory t q=memory u q.
Proof.
intros C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Run q Q.
set(Extra:=fun a:word 64=>w2n a+8<=w2n hp/\forall b len,YcI u parent b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
set(R:=fun a=>Yg0h bs tx msg((old++fresh)++warm)parent fence a \/Extra a).
assert(Sites:YiX u parent R/\YuL u R).
{ refine(Yg0k u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Extra R(fun _ H=>H) (fun _ H=>proj1 H)_ _).
- intros l data cap Slot Data Cap Fit Low a(_&Away).
apply(Away data(8*cap));right;exists l,cap;auto 8.
- intros b len Seg a(_&Away);apply(Away b len);now left. }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
pose proof(Yf8O u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|[B _]];[exact(Yf8W u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia|now left]. }
assert(Away:forall a,R a ->YAM parent a/\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Low]|[Low _]].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply Yp5;[exact Fr|cbn in J;intuition lia|lia]|
apply Yp5;[exact Fr|lia|lia]]. }
exact(Yf8s u t parent child hp R M Fr Gap(proj1(proj1 I))Ch Ptr Limit Band
(or_introl(or_introl(or_intror eq_refl)))Away(proj1 Sites)(proj2 Sites)Run q Q).
Qed.
End Qbal.

Module Qbam.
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
Import QaA QcM Qjg QhF QbS7 Qw3 QbNV QbNA Qx2 Q99 Qbal Qar QY Qa3 QU Qm0 QLV QrX QrP QnZ Qap QfN Qn5 QaC QkU Qd5 QQ QUL Qcd QeN Qbj QaI QN Qaq Qas Qb9g Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaA QcM Qjg QhF QbS7 Qw3 QbNV QbNA Qx2 Q99 Qbal Qar QY Qa3 QU Qm0 QLV QrX QrP QnZ Qap QfN Qn5 QaC QkU Qd5 QQ QUL Qcd QeN Qbj QaI QN Qaq Qas Qb9g Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YgXk {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,Y7z bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->
Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Ygl t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YqN s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r&b&len&I&Seg&Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(Yf4F s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:YcY t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yc0 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yx7 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yx7 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yx7 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.

Definition YgXl {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:=
exists ws item L,Ya9 start ws/\w2n pl+64<=w2n ws/\
Ycd s ws bs/\Ykl pl bs msg item/\
YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ygx bs pl bo tx log msg fence L item/\
Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\
Yav(YcI s parent)item/\
(forall r,List.In r L ->Yav(YcI s parent)r).

Theorem YgXm {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yed s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycp s bs tx msg fence first[(parent,previous)] ->Yct s parent previous ->
YIA s parent bs pl rows n bo arr tx log builder msg fence first ->Yuu s parent fence ->
w2n log+YJ<=w2n tx ->
YgXl start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(Ydd,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After
(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows&ItemAway&RowAway)E.
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgXj s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf8M s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbG k _(Ybx k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yav(YcI s parent)r ->
forall b len a,YZ r b len ->YB b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YB in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
refine(YgXk s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
+apply Early;unfold YB in B;lia.
+apply Early;unfold YB in T;lia.
+apply LK;right;right;now left.
+apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcA s hp _ _ _ _ Rep Base Wide b len S)))).
+apply Early;unfold YB in J;lia. }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yis s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YB in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(YkU s hp ws item Low C0 b len(or_intror Seg))))).
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YqN s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK).
Qed.
End Qbam.

Module Qban.
Import QY.
Import asm.
Import Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qir QcM QbSN Qo3 QlT Qrf QsA Qar QT QoR Qd1 Qah QIe QU QT7 QaJ QaX Qbe Qap Qb4 Qps QbB Qd5 Qa4 QQ Qwb QaL Qcm Qab QaD Qcu Qcg Qaf QJ Qcd Qac Qse Qb5Q Qaa Q8O QN Qaq QG Qad QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import QbR8 QAt Qw3 Qx2 Qjg QDI Qb4I QaC Qj8 QCs.

Import QN QU Qap QQ QJ QZ QaF QaO QbX Qrj Qb8 Qpd Qn5 QbM Qa3 QvX QRa QbU Qbu QbNg QvS QwY Qoy QbR Qar.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbp QdB QOb QkU Qae QbQA QnZ QrP Qkm QbVj Qb9 Qas QaI.
Lemma switch_packet_live {F}(a b:state 64 F)parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
Yl b=Yl(Yfj a parent previous) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
packet_live a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
packet_live b b parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Eq Before After Live.
destruct(YKR a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)
as(L&Rows&Clear).
assert(Mem:memory b=memory a)by exact(f_equal(@memory _ _)Eq).
assert(Keep:forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Eq:globals b=globals(Yfj a parent previous)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,YlS,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Keys:forall k,List.In k YlS ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)
by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(Post:Ybw b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
{ pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&wm&Ptr&Al&Max&_) &_) &_).
refine(Yww a b hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact Ptr|unfold Yo;rewrite Keys;[exact Ptr|cbn;tauto]|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|intros;now rewrite Mem].
- intros k I;apply Keep;right;apply in_or_app;now right. }
destruct Post as(prior& (rn&State) &Low).
exists prior;split;[exists rn,L;exact State|split;[exact Low|]].
intros hp r P R Reg.
destruct State as(_&_&_&_& (top&os&fs&wm&Lay) &_&Ext&Cv).
destruct(Cv _ Reg)as(q&J&Addr).
pose proof(proj1(proj1(proj1(Ext top os fs wm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
assert(q=r)by exact(Ya7 b top hp q r Q R Addr);subst q.
intros base len c k Alloc;apply(Clear r J base len c k).
unfold YcI,Yev,Yj in*;now rewrite Mem in Alloc.
Qed.
End Qban.

Module Qbao.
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
Import QaA QcM Qjg QhF QbS7 Qw3 QbNV QbNA Qx2 Q99 Qbal Qar QY Qa3 QU Qm0 QLV QrX QrP QnZ Qap QfN Qn5 QaC QkU Qd5 QQ QUL Qcd QeN Qbj QaI QN Qaq Qas Qb9g Qad Qae.
Open Scope N_scope.
Import Qbam QbNe Qbae QbQA Qb4C Qxs Qb9 QtN QaR.
Lemma YgXn {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
(forall ws item,Ycd s ws bs ->Ykl pl bs msg item ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yav(YcI s parent)item) ->
YgXl start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder(ws&item&L&Work&PW&Pl&Loc&C&Gap&prior& (rn&State) &Floor)
(other&Live&_&Clear)Sep.
destruct(Yg0V s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L State))Live)as(small&Meet&Spec).
assert(Low:YQP lo small)by(intros p R;exact(Floor p(proj1(proj1(Spec p)R)))).
destruct(YgXV s bs pl rows n bo arr tx log address builder msg fence first lo small Meet Low)
as(L' &Rows&Only).
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(ExtY top os fs wm Layout)))as Each.
exists ws,item,L';refine(conj Work(conj PW(conj Pl(conj Loc(conj C(conj _(conj Rows(conj(Sep ws item Pl Loc C)_)))))))).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
destruct State as(_&_&_&_&_&_&Ext&Cv).
destruct(Cv _(proj1(proj1(Spec _)(Only r I))))as(q&J&Eq).
pose proof(proj1(proj1(proj1(Ext top os fs wm Layout))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(Each r(in_or_app _ _ _(or_introl I))))as R.
assert(q=r)by exact(Ya7 s top top q r Q R Eq);subst q.
apply(Gap b len c k);[do 7 right;exists r;auto|exact S].
- intros r I;exact(Clear top r(proj1 Layout)(proj1(Each r(in_or_app _ _ _(or_introl I))))
(proj2(proj1(Spec _)(Only r I)))).
Qed.
End Qbao.

Module Qbap.
Import QBj Qac QU QaF QJ Qxx Qrj.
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
Import QN Qap QQ QaO Qb8 Qpd Qn5 QbM QvS QwY Qar QbNi Qd8 QY QT QbQs Q99 QbQt QOb QcZ QJN Qcx QeN QfN QUL Qcg Qb7x Q6O Qoy QdB QbR.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbVj Qx2 QaC Qpt Qm0 QbQp Qbag Qbak Qbah QHg QvX Q87 QyU Qbam QnZ Qban Qbao QbQA Qas QhF QbNV Qjg.
Section Child.
Context {F:Type}(initial head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.

Definition YgXo(s:state 64 F):Prop:=
forall child rec parent previous kind message,
Ya3 s child rec ->YiQ s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->YH parent ->YjH s bs tx msg fence first parent ->
forall u,Yl u=Yl(Yfj s parent previous) ->
reached finish_body s Ydd u ->YF u parent ->Ya u(strlit "child")child ->
mapped u ->G u ->C u ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->Ycp u bs tx msg fence first[(parent,previous)] ->
Yct u parent previous ->Yuu u parent fence ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->
forall c,evaluate(Ydd,u)=(None,c) ->
forall ws item,Ycd u ws bs ->Ykl pl bs msg item ->
YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first ->
~Yav(YcI u parent)item ->C c.

Theorem YgXp(s t:state 64 F)result:
mapped s ->G s ->C s ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Y8Z bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
(forall rec parent,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->memory s rec=panSem.Word parent ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)) ->
YgXo s ->C t.
Proof.
intros M Gs Cs BL LT Pl Bo(Joint&child&rec&parent&previous&kind&message&Stack&Link&Kind&
Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog)Flow Run Live Merge.
refine(YgXa head s t child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb
M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo Chain Pk Logs Floor Flow Run BL LT Cs _).
intros u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YgXi initial s u v child parent previous o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
BL LT Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero ltac:(now rewrite Mem,Dom,Byte)Lu Arm Ok).
- unfold Yk0 in Arm,Site.
destruct(Ypr Ydd Yt3 _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&End).
pose proof(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as LogsU.
assert(Lc:C c).
{ destruct(classic(C c))as[Done|Bad];[exact Done|].
pose proof(switch_packet_live s u parent previous bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96)Frame BL LT(Live rec parent(proj1(proj2 Stack)) (proj1 Link)))as Safe.
assert(Layout:YgXl initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
{ refine(YgXn initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Lu Safe _).
intros ws item Placed Loc Prefix;apply NNPP;intro Conflict;apply Bad.
exact(Merge child rec parent previous kind message Stack Link Kind Above Fr Rlog u Frame
(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Ev Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ ws item Placed Loc Prefix Conflict). }
exact(YgXm initial u c child parent previous bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96)kb Mu Fr Above Ch Iu Cu Pu LogsU Fu LT Layout Succ). }
pose proof(Y6D u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu LogsU Fu)as Sites.
destruct(Yg0i head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yz3;cbn;tauto);exact Zero).
exact(YgXd initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb BL LT
c v Yt3 parent previous o(or_intror eq_refl) (YQ _ _ _ _ Succ Mu)Fr Ic ZeroC Lc End Ok).
Qed.
End Child.
End Qbap.

Module Qbaq.
Import Qcg Qag QbY QbQB QbQC QbQA QbQH Q0K Qb8f Qb4H Qb8E QWI Qb6.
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
Import QN QQ QvS Qar QT Qcx Qoy QdB.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaR QbQp Qdg QY Qqp QpV QaC QbQu Qac QJ QHh QcR QhB QaX Qd1 QwA Qpk Qah Qcu QU Qh0 QmT QbR4 Qx2 QbVi Qbae Qbaf Qbap Qok QbR9 Qo3 Qb5P QHg Qb8 QcZ QwY QaO Qpd QaA QbVk.
Section StorageFinish.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=F).
Let Layout:= (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YgXq(x:state 64 F):Prop:=
forall child rec parent previous kind message rest,
YaK x child rec((parent,previous)::rest) ->
YiQ x rec parent previous kind message ->kind<>n2w 2 ->
Ybg x parent msg/\holds(suspended_output parent rec)(memory x) /\
YjH x bs tx msg fence first parent.

Definition YgXr(x y:state 64 F):Prop:=
forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv x YfL ep ->
evaluate(YfL,ep)=(None,y) ->Yl en=Yl ep ->reached YfL ep Qcx.finish_body en ->
mapped en ->G en ->Layout en ->Yj4 x en ->
((exists rv,result=panSem.Return rv/\Yl y=Yl z) \/
(exists exn,result=Exception(strlit "EvmErr")exn/\exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl y=Yl u)) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
Layout z \/
(YgXq x/\
(forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yj en ptr 16=panSem.Word(n2w 2) ->Layout z) /\
(Y8Z bs pl rows n bo arr tx log buf msg fence first en ->
(exists child rec parent prev rest,YaK x child rec((parent,prev)::rest) /\Y97 x parent msg) ->
YgXo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en)).

Theorem YgXs(x y:state 64 F):
mapped x ->G x ->Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->Ya x(strlit "done")(n2w 1) ->
evaluate(Ybv,x)=(None,y) ->~Ya y(strlit "go")(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(exists pre,Yl x=Yl(dec_clock pre) /\clock x<=clock pre/\
YfA start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\
YbR start pre/\
YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)) ->
Ycj y ->Layout x ->YgXr x y ->Layout y.
Proof.
intros M Gx Lx Fit Before After Low Addr Done Run Go Pl Bo(pre&X&Cut&Sep&Buffer&Joint)Stack Cx Child.
destruct(Yevo x y Done Run)as(ep&_&Epi& [(Stop&_)|(Test&At&Arm)]);[contradiction|].
destruct(Y80 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YgXY start x ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
M Low Before After Addr Epi High Pass Pres Cx)as(Ce&ws&item&Old&New&Loc).
pose proof(YQ _ _ _ _ Epi M)as Me.
destruct(YgAe ep y Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact Me).
pose proof(Yoy x ep en High(Ymx ep en Same))as Hentry.
assert(Move:forall a b:state 64 F,Yl b=Yl a ->Layout a ->Layout b).
{ intros a b;apply(Yjb start a b bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After). }
assert(Cen:Layout en)by exact(Move ep en Same Ce).
assert(Body:forall result,
((exists rv,result=panSem.Return rv/\Yl y=Yl z) \/
(exists exn,result=Exception(strlit "EvmErr")exn/\exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl y=Yl u)) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->Layout z).
{ intros result Flow Eval.
destruct(Child ep en z result Epi Test At Arm Same Visit Men Gen Cen Hentry Flow Eval)as[Direct|(Fields&Create&Msg)];[exact Direct|].
pose proof(YtU start pre x X Cut Buffer)as Bank.
destruct(YzH start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head&_&All).
assert(Saved:YgA6 bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)).
{ split;[exact(Ypn bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(YzC x ep en bs tx msg Replay(YyQ ep en bs tx msg Same))as Ext.
pose proof(Yp3 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(YeL x ep en bs tx msg fence first Pres(Ya1 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf2e x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:YgA4 bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf3x x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct(YgA9 bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen)))ReservedWords(Yeta x ep en log Same Pass)Seed
(YgA7 bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Saved))
as[(Entry&Back)|(ptr&Cur&Tag)];[|exact(Create ptr Cur Tag)].
refine(YgXp start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
en z result Men Gen Cen Before After Pl Bo Entry _ Eval _ _).
3:{ intros child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict.
pose proof(proj1(proj2 St))as Cur.
destruct(Back rec parent Cur(proj1 Link))as((kid&prev&rest&Chain) &Preserved).
assert(BeforeMsg:w2n bs<=w2n msg).
{ pose proof Prefix as(_&_&_&hp&os&fs&wm& (_&_&_&BT&TF&FM&_) &_);lia. }
assert(Bad:Y97 x parent msg).
{ exact(YgMy x ep en u parent previous bs tx msg fence first pl ws item Same Frame Old New Loc BeforeMsg Rlog Cu
(fun b len A=>proj1(Preserved b len A))w q(proj1 Prefix)Conflict). }
exact(Msg Entry(ex_intro _ kid(ex_intro _ rec(ex_intro _ parent(ex_intro _ prev(ex_intro _ rest(conj Chain Bad))))))
child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict). }
2:{ intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child&prev&rest&Chain) &Preserved).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(Yg7d x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)
M ltac:(lia)Addr Low Reg Before After Epi Same(Yeta x ep en log Same Pass)Preserved
(All child rec _ Chain parent prev(or_introl eq_refl))). }
destruct Flow as[(v&E&_)|(v&E&_)];[left|right];exists v;exact E. }
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&H&Catch&U)].
- exact(Move z y Frame(Body _(or_introl(ex_intro _ rv(conj eq_refl Frame)))Return)).
- pose proof(Body _(or_intror(ex_intro _ exn(conj eq_refl(ex_intro _ h(ex_intro _ u(conj H(conj Catch U)))))))Throw)as Cz.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YQ _ _ _ _ Throw Men)).
apply(Move u y U).
refine(YgXZ start h u bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Mh _ Catch(Move z h H Cz)).
destruct Stack as(ev&rec&Fr&Lo&Gap&St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YhZ y u ev rec);[|exact St].
change(Yy(Yl u)=Yy(Yl y));now rewrite U.
Qed.
End StorageFinish.
End Qbaq.

Module QUF.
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



Import Qto QHg Qqp Qbaq Qdg Qb8 QY Qh0 QcZ QZ Qap Qak QbY QaF QaO QjZ Qac QN Qma QwY Qae QIF QbVz.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition YgXt {F}(x:state 64 F)bs tx msg fence first parent rec:Prop:=
Ybg x parent msg/\holds(suspended_output parent rec)(memory x) /\
YjH x bs tx msg fence first parent.

 



Definition Yry {F}(s en:state 64 F)child rec parent prev kind message rest:Prop:=
YaK s child rec((parent,prev)::rest) /\YiQ s rec parent prev kind message/\
kind<>n2w 0/\YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\
w2n child+280<=w2n prev/\YH parent/\w2n prev+104<=w2n parent/\
YF en child/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
YiQ en rec parent prev kind message.

Lemma YYj {F}(start x ep s:state 64 F):
YbR start x ->eval ep YkW=Some(ValWord(n2w 0)) ->
Yl s=Yl ep ->Yj4 x s ->
exists child rec parent prev kind message rest,Yry x s child rec parent prev kind message rest.
Proof.
intros(child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf)
Test Same Protection.
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YF in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(
change(FLOOKUP(globals(Yl ep))(strlit "cur_cont")=Some(ValWord rec));rewrite<-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yj s rec i=Yj x rec i).
{ intros i L;unfold Yj;apply Hi;change(w2n Yz)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia. }
assert(Nz:Yj x rec 16<>panSem.Word(n2w 0)).
{ unfold YkW in Test;cbn[eval]in Test.
destruct(eval ep(Yba(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(Ymk _ _ _ _(Ydx ep _ rec 16 Ce)L)as E.
change(Yj(Yl ep)rec 16=panSem.Word tag)in E;rewrite<-Same in E.
change(Yj s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg8t x root stack child rec tail N Ch Pk Nz)
as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
exists child,rec,parent,prev,kind,message,rest.
refine(conj(conj Act(conj Cur Ch))(conj Link(conj Nk(conj Fc(conj Rlo(conj Ord(conj Gap(conj Fp(conj Gp _))))))))).
split;[unfold YF;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|]].
unfold YiQ;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link.
Qed.

Lemma YgXu {F}(s x en:state 64 F)child rec parent prev kind message rest:
Yl x=Yl s ->Yry x en child rec parent prev kind message rest ->
Yry s en child rec parent prev kind message rest.
Proof.
intros Frame((Ev&Cur&Chain) &Link&More).
pose proof(f_equal(@memory _ _)Frame:memory x=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals x=globals s)in Ev,Cur.
split;[exact(conj Ev(conj Cur(Yip x s _ _ _(eq_sym Mem)Chain)))|].
unfold YiQ,Yj in Link;rewrite Mem in Link;exact(conj Link More).
Qed.

Lemma YgXv(s x en:state 64 HostMemory.HostMemory)parent tx msg bs:
Yl x=Yl s ->YH parent ->Yj4 x en ->
Yfu s en tx msg ->Yyc s parent msg bs ->Yyc en parent msg bs.
Proof.
intros Frame(Low&Roof&_) (High&_) (Root&_) (pm&addr&Slot&Field&Key&Where).
assert(Keep:forall p,w2n parent<=w2n p ->memory en p=memory s p).
{ intros p P;rewrite High;[exact(f_equal(fun z=>memory z p)Frame)|change(w2n Yz)with scratchStart;lia]. }
exists pm,addr;split;[|split;[|exact(conj Key Where)]].
- unfold Yj;rewrite Keep;[exact Slot|].
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- destruct Where as[->|Top];[now rewrite Root|].
unfold Yj;rewrite Keep by lia;exact Field.
Qed.
End QUF.

Module Qbar.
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
Import QbXI Q99 QEk QY Qb9z Qb9w QU QzA QAw Q9f Qm0 QZ Qap QfN Qn5 QRG QQ Q2e QPV Qy0 QsJ QiP QUL Qbz Q4n QeN QN Qb9p QLD Qbi Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Theorem YgXw {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycp u bs tx msg fence first frames ->List.In(parent,previous)frames ->Yct u parent previous ->
mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->Yuu u parent fence ->
evaluate(Ydd,u)=(None,t) ->
forall a,Y4Z parent a ->memory t a=memory u a.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor Run.
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/Y4Z parent a).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n parent+112 \/w2n parent+280<=w2n a).
{ intros a[->|[->|Hi]];try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->w2n parent<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->YAM parent a/\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros i J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Log:YiX u parent P).
{ destruct(Logs u eq_refl hp old fresh warm L)as(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(i&J& ->)|Span];specialize(High _ A).
- cbn in J;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:YuL u P).
{ pose proof(YfA5 u parent previous(YeK u parent previous Pk))as Own0.
destruct Pk as(tab&kk&nn&oo&cc&sz&st&Htab&_).
assert(Etab:Yaa(memory u)parent 136=tab)by(unfold Yaa;unfold Yj in Htab;now rewrite Htab).
assert(D0:Qb9z.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf9x u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf9y u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfSS u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfIZ u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf9o u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Yaa(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Yaa;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf9j u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YmQ en tab keys nodes ord cap size stride).
{ refine(YUb u en tab keys nodes ord cap size stride R(YbD _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a A;specialize(High _ A).
destruct Order as(Floor0&O&N&Kt&Tab).
split;[change(w2n Yz)with scratchStart;lia|unfold YE6,Ys3;lia]. }
intros a W.
exact(Yf8s u t parent child hp P Mu Fr Above(proj1(proj1 I))Ch Ptr Limit
(fun p H=>or_intror(High p H)) (or_introl eq_refl)Away Log Union Run a(or_intror W)).
Qed.
End Qbar.

Module Qbas.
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
Import Qeo QbXI Qgl QY QT QyU QTp QBj QvX Qap QakF QkD QpU QaF Qn5 QaU Qa1 QQ QTG QWN Qxx Qad4 Qd4 Qrj QRK QwB Qcg QJ QbDZ Qkr QN QRh Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YgXx ev a:YH ev ->Y4Z ev a ->
w2n ev<=w2n a/\(forall i,i<=232 ->i<>112 ->a<>(ev+n2w i)%w).
Proof.
intros Fr Where.
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a).
{ destruct Where as[->|Hi];[left;apply frame_offset;[exact Fr|lia]|now right]. }
split;[lia|intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite(frame_offset ev i Fr ltac:(lia))in Eq;lia].
Qed.

Lemma YgXy {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall a,Y4Z ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
intros a Watch;destruct(YgXx ev a Fr Watch)as(Above&Off).
assert(Free:YdD6 ev a)by(intros i I;apply Off;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDB s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YgXz {F}(s t:state 64 F)args ev rec r:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,Y4Z ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YCU s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YgXy en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YgXy en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YgY0 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(YoF,s)=(None,t) ->
forall a,Y4Z ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YfTR s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros a Watch;destruct(YgXx ev a Fr Watch)as(Above&Off).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgo s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMq s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydg5 s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yz<=w2n ev)in Low;lia|exact Sep].
Qed.

Theorem YgY1 {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=YzQ \/p=Yt3) ->mapped s ->YH ev ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,Y4Z ev a ->memory t a=memory s a.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq YoF(Yza p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Ypr YoF(Yza p)s t r ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydgz s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YQ _ _ _ _ SetData M)as Mu.
intros a W;rewrite<-(YgY0 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData a W).
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YXD 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YXD 1],u)=(r,t))in Push];
eapply(YgXz u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End Qbas.

Module Qbat.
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
Import QIF QbWU Qar QY QyU QTp Q7n QBj QvX Qap QakF Qn5 Qbq QQ QTG Qxx Qhz Qrj QRK QbDZ QaI QN QEo Qad QRh Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Records.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first.

Definition record_room(s:state 64 F):Prop:=exists hp,Yo s hp/\w2n hp<=scratchStart/\
w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp.

End Records.

Section Low.
Context {F:Type}(tx msg:word 64).
Lemma YgY2(s t:state 64 F):
record_room tx msg s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Yfu s t tx msg/\record_room tx msg t.
Proof.
intros(hp&H&Max&Msg&Tx)D B K W.
assert(P:Yo t hp)by(unfold Yo;rewrite K;exact H).
split;[|exists hp;auto].
refine(YgOY s t tx msg hp hp H P(N.le_refl _)D B _).
intros p I;apply W.
exact(N.le_trans _ _ _(YgOX s tx msg hp H ltac:(lia)ltac:(lia)p I)Max).
Qed.

End Low.

Section Result.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first.

Lemma YgY3(s:state 64 F):Tables s ->record_room tx msg s.
Proof.
intros(hp&o&f&w&H&_&Max&_&T&Fm&L&A&_).
exists hp;split;[exact H|split;[exact Max|split;lia]].
Qed.

Lemma YgY4(s t:state 64 F)ev rec:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(YoF,s)=(None,t) ->
Yfu s t tx msg.
Proof.
intros M Fr Ix Zero Run.
destruct(YfTR s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj2 Ix)))as(h&o&f&w&H&_&Max&_&T&Fm&L&A&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
refine(YgOY s t tx msg hp top Ptr Hst(proj1 Span)D B _).
intros a WordAt.
pose proof(YgOX s tx msg hp Ptr ltac:(lia)ltac:(lia)a WordAt)as Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgo s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yp5;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yz)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMq s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydg5 s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.

Theorem YgY5(s t:state 64 F)p ev rec r:
(p=YzQ \/p=Yt3) ->mapped s ->YH ev ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yfu s t tx msg/\record_room tx msg t.
Proof.
intros Q M Fr Ix Zero Run Flow.
assert(Shape:p=Seq YoF(Yza p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Ypr YoF(Yza p)s t r ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YgY4 s u ev rec M Fr Ix Zero SetData)as GU.
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydgz s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaW r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ys5(Yza p)u t ev rec 1 r(Ydgi p Q)
Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
destruct(YgY2 tx msg u t(YgY3 u(proj1(proj1(proj2 Iu))))D B ltac:(apply Keys;cbn;tauto)Low)as(K&R).
exact(conj(YgB s u t tx msg GU K)R).
Qed.
End Result.
End Qbat.

Module Qbau.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QIF QbWU QbNi Qar QhE Qb8 QT Qa3 QU Qm0 QZ Qap Qn5 QRG Qd5 QQ QbDE QPV Qy0 QaE Q9K Qb9 QayZ QaI QN Qaq Qat QaQ Qb9p Q87 Qb9g QLD Qad Qbt QaW.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.

 
Lemma YgY6 {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:
YF8 s bs tx msg fence first hp old fresh warm owns ->
forall p,record_word s tx msg p ->Yh9 bs tx msg(old++fresh)p.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)
p[->|(spec&Kind& [->|(h&r&b&len&Ptr&Slot&Tr&Seg&Cell)])].
- right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold YB;destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(Ya7 s h hp r q(proj1 Tr)Ready Same)as Id;subst q.
right;right;right;exists r,b,len;auto.
Qed.

Lemma YgY7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage ret:
mapped s ->Ya s(strlit "child")child ->YH child ->
YeT s bound child account storage ->Ybg s child msg ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Yfu s t tx msg.
Proof.
intros M Ch Fr Access Links Tables Run.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(YaN YI(Yh guestFn_rollback_child_access)s)as(k&Debit).
destruct(YfSY s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)
as(_&_&_&_&hp&o&f&Initial&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Ptr:Yo t hp).
{ assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbG key _(Ybx key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
unfold Yo;rewrite Keys;exact(proj1 Initial). }
refine(YgOY s t tx msg hp hp(proj1 Initial)Ptr(N.le_refl _)D B _).
intros p W;apply Cold;exact(YgY6 s bs tx msg fence first hp o f _ O Initial p W).
Qed.

Theorem YgY8 {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yed s parent previous bs pl rows n bo arr tx log builder msg fence first ->
(forall hp old fresh warm,YV5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=Yg0h bs tx msg((old++fresh)++warm)parent fence in
YiX s parent P/\YuL s P) ->
evaluate(Ydd,s)=(None,t) ->
Yfu s t tx msg.
Proof.
intros builder M Fr Gap Ch(Stack&Handles)Sites E.
destruct(YAI s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf8M s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf8O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=Yg0h bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf8W s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YAM parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf8s s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
refine(YgOY s t tx msg hp top Ptr P(proj1 Span)D B _).
intros p W;apply All;left;left;left.
pose proof(YgY6 s bs tx msg fence first hp old fresh warm
(YS bs pl rows n bo arr tx log builder fence first)Layout p W)as Cell.
destruct Cell as[X|[X|[X|(r&b&len&I&Seg&C)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;split;[apply in_or_app;now left|auto].
Qed.
End Qbau.

Module Qbav.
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
Import QbXI Qbas QIF Qbat Qbau Qar QhE Qb8 QFZ QY QT QyU QU2 QU Qun QBj QZ Qap QaF QbM Qn5 Qpd QQ Qhz Qrj QaE QXy QaI QN Qat QUD Qcp QRh.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Lemma YgY9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->Ya s(strlit "child")child ->YH child ->
YeT s bound child account storage ->Ybg s child msg ->
evaluate(YhR,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfu s t tx msg.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVp s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
refine(YgB s en(set_locals(locals s)last)tx msg(Ygy s en tx msg eq_refl)_).
refine(YgB en last(set_locals(locals s)last)tx msg _(Ygy last(set_locals(locals s)last)tx msg eq_refl)).
exact(YgY7 en last bs pl rows n bo arr tx log builder msg fence first child bound account storage ret M Name Fr
(Yit s en bound child account storage eq_refl Access)Links(YQ2 s en _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl)Body).
Qed.

Theorem YgYA {F}(s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
YeM bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->
YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybg s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yjx,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yfu u t tx msg/\record_room tx msg t/\
(forall p,Y4Z parent p ->memory t p=memory u p).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Run Flow.
assert(Valid:Yyd u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Ypr YhR _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaN YI YhR u)as(k&W).
destruct(Yf8C s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(Ypr YUj _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Ypr Ypu _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgk a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7u a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YLr a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YeT u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeT;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(YhG s u bound x Mem Dom Be Ra)(conj(YhG s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgY9 u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru(Ynu s u child msg Mem Links)Roll(proj1(proj1(proj2 Active))))as Ka.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
assert(Kc:Yfu a c tx msg).
{ refine(proj1(YgY2 tx msg a c
(YgY3 bs pl rows n bo arr tx log builder msg fence first a(proj1(proj1(proj2 Ia))))D B
(Y67 a c None _(proj1 Ma)Account)_)).
intros p L;apply(YLr a c parent None(proj1 Ma)Act Account).
intros i I;apply Yp5;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct(YgY5 bs pl rows n bo arr tx log builder msg fence first
c t YzQ parent previous r(or_introl eq_refl)Mc Fr Ic FC End Flow)as(Kt&Room).
refine(conj(YgB u a t tx msg Ka(YgB a c t tx msg Kc Kt))(conj Room _)).
intros p Watch;destruct(YgXx parent p Fr Watch)as(Above&Off).
rewrite(YgY1 c t YzQ parent previous r bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC End Flow p Watch).
rewrite(YLr a c parent None(proj1 Ma)Act Account p).
- rewrite High;[now rewrite Mem|pose proof(proj1 Fr);lia].
- intros i I;apply Off;unfold accounting_slots in I;cbn in I;lia.
Qed.
End Qbav.

Module Qbaw.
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




Import QbXI Qbas QIF Qbat QbVj QyU Qah Qa3 QU Qce Qpt QvX Qm0 QZ Qap QbU Qbu QaF QJB QQ Qxx Qrj QJ QN Qy8 QRa QbX QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Context {F:Type}(base:state 64 F)(tx msg parent:word 64).
Let Good:=fun s=>Yfu base s tx msg/\record_room tx msg s/\
(forall p,Y4Z parent p ->memory s p=memory base p).

Lemma YgYB(s t:state 64 F):
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall p,w2n p+8<=scratchStart ->memory t p=memory s p) ->
(forall p,Y4Z parent p ->memory t p=memory s p) ->Good s ->Good t.
Proof.
intros D B K W High(Known&Room&Old).
destruct(YgY2 tx msg s t Room D B(K _(or_intror(or_introl eq_refl)))W)as(Step&New).
refine(conj(YgB base s t tx msg Known Step)(conj New _)).
intros p Wp;rewrite(High p Wp);exact(Old p Wp).
Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yr9)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi0)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgYC(s t:state 64 F):
YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YwQ s scratchStart(w2n parent) ->
evaluate(Yr9,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Ydft s t scratchStart(w2n parent)(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbG _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YgYB;[exact Dom|exact Be|exact Keys|intros;apply K;now left| |exact Gi].
intros p W;apply K;right;exact(proj1(YgXx parent p Fr W)).
Qed.
Local Example release_writes_checked:Ypk Yi0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgYD(s t:state 64 F)r:
mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(Yi0,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeW Yi0 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBA _ _ _ _ _ _(proj1 M)Ev(YyU _ _ Glob)(Ywf _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgR Yi0 s a(proj1 M)Safe(Yi0,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbG _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

eapply YgYB;[exact Dom|exact Be|exact Keys|intros;apply HK;lia| |exact Gi].
intros p[->|Hi];apply HK;[rewrite Off by lia;lia|lia].
Qed.
Lemma YgYE root(start s t:state 64 F)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd4 s ->
YH parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yjx \/p=Yk0) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u/\(o=None ->YwQ u scratchStart(w2n parent))) ->
evaluate(Yi1,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi1 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNY _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u/\
(o=None ->YwQ u scratchStart(w2n parent))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yjx u o(or_introl eq_refl)Arm Pick OK)|apply(Arms Yk0 u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).

- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YgYC u t Fr
(YQ _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Ymp Yr9 ltac:(unfold Yma;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.


Theorem YgYF root(start s t:state 64 F)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd4 s ->
YH parent ->YF s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yjx \/p=Yk0) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u/\(o=None ->YwQ u scratchStart(w2n parent))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(Yd4,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YgYE root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq Yi1 Yi0,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi1,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yio Yi1 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.

assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(Yi1,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgYD u t _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.



End Dispatch.
End Qbaw.

Module Qbax.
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
Import QbXI Qbar Qbas Qce QaF QIF Qbav QbQs QvS QbQp Qbaw Qbat Qbau QbNi Q99 QbR Qar QY QT QyU QBj Qcx QvX Qm0 QfN QbM Qn5 QQ QJN QbQt QOb Qxx QUL Qoy QeN QN QdB Qd8 Q87.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgYG {F}(head s t:state 64 F)result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Y8Z bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
Yfu s t tx msg/\
(forall p,YF t p ->forall a,Y4Z p a ->memory t a=memory s a).
Proof.
intros builder G M Gs Pl Bo(Joint&child&rec&parent&previous&kind&message&Stack&Link&Kind&
Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog)Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAE s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)
as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yiy) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yiy,YlS in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yu4;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yed u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YPw s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiL s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous));unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycp u bs tx msg fence first[(parent,previous)]).
{ eapply YfIc;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Yct u parent previous).
{ apply(Ynl s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yuu u parent fence)by(unfold Yuu,Yj;rewrite Mem;exact Floor).
pose proof(Y6D u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ku:Yfu s u tx msg).
{ pose proof(YgY3 bs pl rows n bo arr tx log builder msg fence first s(proj1(proj1(proj1 Joint))))as Room.
refine(proj1(YgY2 tx msg s u Room Dom Byte _ _)).
- apply Keys;unfold Yiy,YlS;cbn;tauto.
- intros;now rewrite Mem. }
assert(Post:Yfu s last tx msg/\record_room tx msg last/\
(forall p,Y4Z parent p ->memory last p=memory s p)).
2:{ destruct Post as(K&_&Hi).
split;[exact(YgB s last t tx msg K(Ygy last t tx msg(eq_sym End)))|].
intros q A a W;unfold YF in A.
rewrite<-(f_equal globals End:globals last=globals t),(proj1(Yb6E u last _(proj1 Mu)Dispatch)),Ev in A;injection A as<-.
rewrite<-(f_equal(@memory _ _)End:memory last=memory t);exact(Hi a W). }
refine(YgYF s tx msg parent finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)_ Flow Dispatch).
intros p v o Which Site Arm Ok.
split.
2:{ intro Eq;subst o;exact(YgAD head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(YgYA s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero View Arm Ok)as(Kv&Rv&Hv).
refine(conj(YgB s u v tx msg Ku Kv)(conj Rv _)).
intros a W;now rewrite(Hv a W),Mem.
- unfold Yk0 in Arm.
destruct(Ypr Ydd Yt3 _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
pose proof(YgY8 u c child parent previous bs pl rows n bo arr tx log buf msg fence first Mu Fr Above Ch Iu Sites Succ)as Kc.
destruct(Yg0i head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yz3;cbn;tauto);exact Zero).
destruct(YgY5 bs pl rows n bo arr tx log builder msg fence first
c v Yt3 parent previous o(or_intror eq_refl) (YQ _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok)as(Kv&Rv).
refine(conj(YgB s u v tx msg Ku(YgB u c v tx msg Kc Kv))(conj Rv _)).
intros a W.
rewrite(YgY1 c v Yt3 parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl) (YQ _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok a W).
rewrite(YgXw u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ a W).
now rewrite Mem.
Qed.
End Qbax.

Module Qbay.
Import QUF QbXJ QbVz QbQt Qce QaF.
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
Import QIF Qb4H Qb8f QpV Qbax QbR9 Qok QvS QbQp Qbad Qb6 Qqp Qbaq Qtz Qb8E Qdg Qar QY QhB Qcx QmT QaX QaM QaC Qpd QQ Qab QJ Qac QaR QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
 





End Pop.
End Qbay.

Module Qbaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QUF QbVz QbXJ Qbay Qtz QjZ Qto Qb8 Qac QbY Qba QY Qh9 Qju Qcm QbB QaX Qa4 Qbe QaF.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Fixpoint saved_pairs(rec:word 64)(tail:list(word 64*word 64)):list(word 64*word 64):=
match tail with
| []=>[]
| (p,r)::rest=>(rec,p)::saved_pairs r rest
end.

Definition Yxo(s:S)rec p:Prop:=
exists ev top tail,YaK s ev top tail/\List.In(rec,p)(saved_pairs top tail).

Section Saved.
Context(bs tx msg fence first:word 64).
Definition YoR(s:S):Prop:=
forall rec p,Yxo s rec p ->
YgXt s bs tx msg fence first p rec/\Yyc s p msg bs.

Lemma YgYH head n:Yze 1 head=Some n ->
YoR(dec_clock(Yc4 head)).
Proof.
intros Meter rec p(ev&top&tail& (A&B&Ch) &Edge).
destruct(YdZw head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Yls _ e r _ Ch _(spill_root(dec_clock(Yc4 head))e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.

Lemma YIN s t:Yl t=Yl s ->YoR s ->YoR t.
Proof.
intros Frame Keep rec p(ev&top&tail&Chain&Edge).
destruct Chain as(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:YaK s ev top tail)by exact(conj A(conj B(Yip t s _ _ _(eq_sym M)Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L&Out&Res) &Target).
split.
- split;[exact(Ynu s t p msg M L)|split;[now rewrite M|exact(Ysy s t _ _ _ _ _ _ Frame Res)]].
- unfold Yyc,Yj;rewrite M;exact Target.
Qed.

Definition YgYI(head:S) (Filter:S->S->Prop)cut(C G:S->Prop):Prop:=
exists x y rec p,QbB.driver_prefix head x/\Yao Yar x=true/\
evaluate(YV,dec_clock x)=(None,y) /\Yao Yar y=true/\
cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\
Yvv(dec_clock x)msg bs/\Yga(dec_clock x)tx/\
YoR(dec_clock x) /\Filter(dec_clock x)y/\Yxo y rec p/\
~(YgXt y bs tx msg fence first p rec/\Yyc y p msg bs).

Lemma YgYJ y:~YoR(dec_clock y) ->
exists rec p,Yxo y rec p/\
~(YgXt y bs tx msg fence first p rec/\Yyc y p msg bs).
Proof.
intros Bad;apply NNPP;intro None;apply Bad;apply(YIN y(dec_clock y)eq_refl).
intros rec p E;apply NNPP;intro Lost;apply None;now exists rec,p.
Qed.



End Saved.
End Qbaz.

Module Qbb0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qbaz QUF QbVz QHg Qb6 Qb8 QY QaO QwY QfN QbP Qap QZ Qmw Qbz QbY Qba QoN.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgYK root stack ev top tail rec p:
nested_frames root stack((ev,top)::tail) ->List.In(rec,p)(saved_pairs top tail) ->
exists prev,List.In(p,prev)tail/\w2n prev+104<=w2n p/\w2n rec+104<=w2n p/\
(rec=top \/w2n ev+280<=w2n rec).
Proof.
revert ev top stack;induction tail as[|(q,r)rest IH];intros ev top stack Nest Edge;[contradiction|].
inversion Nest as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Edge as[E|More].
- injection E as<- <-;exists r;split;[now left|].
inversion Sub;subst. all:split;[assumption|split;[lia|now left]].
- destruct(IH q r stack0 Sub More)as(prev&InP&Fit&Bound&Pos).
destruct(YaM _ _ _ Sub)as((_&Floor&_) &_).
exists prev;split;[now right|];split;[exact Fit|split;[exact Bound|right;destruct Pos;subst;lia]].
Qed.

 
Lemma YgYL(s t:S)ev p prev bs tx msg fence first:
Ypg s t ev ->YH p ->w2n ev+280<=w2n prev ->
Yct s p prev ->Yb6 s t bs tx msg fence first ->
YjH s bs tx msg fence first p ->YjH t bs tx msg fence first p.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Pres R.
specialize(Above l L);change(w2n p+280<=2965299200)in Roof.
assert(High:forall b i,w2n prev<=w2n b ->w2n b+i<=w2n p+280 ->Yj t b i=Yj s b i).
{ intros b i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros l' a c Slot Ptr Cap Small Low.
rewrite(High p 88 ltac:(lia)ltac:(lia)),L in Slot;injection Slot as<-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Ptr;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
destruct(R l a c L Ptr Cap Small Low)as(Fit&owns&Rt&O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.

Theorem YgYM(s t:S)ev top tail root stack bs tx msg fence first:
YaK s ev top tail ->YaK t ev top tail ->
nested_frames root stack((ev,top)::tail) ->Yyw s tail ->
Ypg s t ev ->Yb6 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
YoR bs tx msg fence first s ->YoR bs tx msg fence first t.
Proof.
intros Cs(At&Bt&Ct)N Full Hi Pres Msg Output Old rec p(e&r&fs& (A&B&Ch) &Edge).
rewrite At in A;injection A as<-;rewrite Bt in B;injection B as<-.
pose proof(Yls t ev top _ Ct _ Ch)as Eq;injection Eq as<-.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))
as((Links&Out&R) &pm&addr&Slot&Field&Key&Place).
destruct(YgYK root stack ev top tail rec p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ylv _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yj t p i=Yj s p i).
{ intros i Small;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+unfold Ybg,Yaa in Links|- *;unfold Yj in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+split;[|exact(YgYL s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)];apply Hi;
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Qbb0.

Module Qbb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qad8 QDx Qpm QajJ QQ8 QGt Qaqc QHS Qb3r Qb3s Qc4 Qb4 Qzm Qtn.
Lemma YgYN {F}(s t:state 64 F)ev rec parent item sp r:
mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
YKk s ev rec parent ->evaluate(swap_call,s)=(r,t) ->YaW r ->
YKk t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
exact(Yes9 en u ev rec parent(n2w 0)item sp _ M Fr Fp Gap Above eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgYO {F}(s t:state 64 F)ev rec parent item r:
mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->
YKk s ev rec parent ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
YKk t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ye0n _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Flow).
- pose proof(Ye0n _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Logic.I)as Lx.
pose proof(YQ _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(YhE _ _ _ _ Charge);exact Item).
assert(H:eval x(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycf x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Yba(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;exact Lx.
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YgYN x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Flow).
*pose proof(YgYN x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Logic.I)as Lu.
exact(Ye0n swap_end u t ev rec parent 1 r eq_refl(YQ _ _ _ _ Swap Mx)Fr Fp Gap Above(proj1 Lu)(proj1(proj2 Lu))(proj2(proj2 Lu))Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YgYP {F} b(s t:state 64 F)ev rec parent r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
YKk s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YKk t ev rec parent.
Proof.
intros Range O M Fr Fp Gap Above Live Run Good;pose proof(YdCY b Range)as L.
unfold QQ8.routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdCa(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdCa;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdCc b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdCd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YgYO en u ev rec parent _ result M Fr Fp Gap Above A Live Body G)as Lu.
exact(Ye1K u t ev rec parent End Lu).
Qed.

Lemma YgYQ {F}(s t:state 64 F)ev rec parent b:
eval s Yaq=Some(ValWord b) ->mapped s ->YH ev ->YH parent ->
w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
(forall z r,evaluate(dispatcher,Ya0 s b)=(r,z) ->Yaf r ->YKk z ev rec parent) ->
evaluate(YA,s)=(None,t) ->YKk t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Transfer Call;set(en:=Ya0 s b)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t b k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ye1K u t ev rec parent(f_equal(@Yy _)End)).
exact(Ye1L entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qbb1.

Module Qbb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QCs Qym QaJ Qap QtZ Qbq QQ Qbm Qkw QN Qaqc QHS Qbb1 Qb3r.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.

Lemma YgYR {F}(s t:state 64 F)ev rec parent left_arg right_arg i j sp r:
YH parent ->w2n ev+280<=w2n parent ->w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YKk s ev rec parent ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
YKk t ev rec parent.
Proof.
intros Fp Above Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
exact(Yes9 en u ev rec parent i j sp v M Fr Fp Gap Above eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.


Theorem YgYS {F} exchange(s t:state 64 F)ev rec parent:
eval s Yaq=Some(ValWord(n2w(YKz exchange))) ->mapped s ->YH ev ->
YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
YKk s ev rec parent ->evaluate(YA,s)=(None,t) ->
YKk t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Live Call.
refine(YgYQ s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
set(en:=Ya0 s(n2w(YKz exchange))).
intros z r Run Good;destruct(Ye3q exchange)as(Route&Look).
apply(YyN en z _ _ _(fun x=>YKk x ev rec parent)r Route Look eq_refl M
(fun x y=>Ye1K x y ev rec parent));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
destruct exchange;
[refine(Ye3V ev rec(fun x=>YKk x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)|
refine(Ye3U ev rec(fun x=>YKk x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)];
first[exact(fun x(w:YKk x ev rec parent)=>proj1 w)
|exact(fun x y=>Ye1K x y ev rec parent)
|exact(fun x y a b i j sp r=>YgYR x y ev rec parent a b i j sp r Fp Above Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx(St&Bk&Out)E Fw;
exact(Ye0n stmt x y ev rec parent fuel rr Checked Mx Fx Fp Gap Above St Bk Out E Fw).
Qed.

Import Qae Qj8 Qb3s Qaqc QCs Qtn.
Theorem YgYT {F}(s t:state 64 F)ev rec parent hp b:
YpZ b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->YH parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
YKk s ev rec parent ->evaluate(YA,s)=(None,t) ->
YKk t ev rec parent.
Proof.
intros Check Fetch M Fr Fp Low Gap Above Hp Max Live Call.
apply Bool.orb_true_iff in Check as[Ext|Sw].
- apply Bool.orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(YgYS false s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
+exact(YgYS true s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
- apply Bool.orb_true_iff in Sw as[Range|Test].
+apply Bool.andb_true_iff in Range as(A&B);apply N.leb_le in A,B.
refine(YgYQ s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
intros z r E G;exact(YgYP b(Ya0 s(n2w b))z ev rec parent r
(conj A B)eq_refl M Fr Fp Gap Above Live E G).
+exact(YesC s t ev rec parent hp b Test Fetch M Fr Fp Low Gap Above Hp Max Live Call).
Qed.
End Qbb2.

Module Qbb3.
Import Qaz Qc4 QaC QbP QaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaF QaL QJ Qaa Qbe QaX Qcm Qat QaE Qa4 Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab Qb4 QaX Qag.
Import Parameters.
Import SourceSemantics.

Import QbDa QaR QmS QqP Qcu QaJ QZ Qb3 Qfb Qcg Qap QaA QY Qad Qae.

Import Qbaz Qbb0 Qbb2 Qaqc QbR5 QbR8 Qb6 Qok Qh7 Qj8 QFh Qtn Qbb1 QbY Qmw Qc4 Qak Qav QAt Qba Qai QoN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgYU(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Y8 s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->
YoR bs tx msg fence first s ->
YfFp s t k \/YoR bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Arena Run Work Saved.
destruct(classic(YfFp s t k))as[Bad|Clean];[now left|right].
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfFq s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)].
{ exact(False_rect _(Clean Other)). }
destruct(YUV start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(YnJ s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[exfalso;apply Clean;now left|].
pose proof(proj1 Next)as(Et&Ct&_).
pose proof Rt as(h&_&_&_&H&A&Max&_&_&_&Msg&Bound&_).
destruct(YpZ(w2n b))eqn:Cb.
2:{ exfalso;apply Clean;right;exists pc,b;auto. }
set(en:=Ybm(Ya5 s)pc)in*.
destruct(YFu en u ev rec h b(or_introl(YfMg b Cb))Fetch M Fr
(YcD s ev rec Live)Gap(proj1 Live)H Max Call)as(_&Keys&Low).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory u);exact(Low a Small). }
refine(YgYM s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))(conj Et(conj Ct Sp))Nest Full _ _ _ _ Saved).
- pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a High;apply Keep;split;[right;exact High|].
intro Eq;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
apply(YfUD s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _));
[rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Old a Small).
- intros i I;unfold Yj;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros p Edge Out.
destruct(YgYK root stack ev rec tail rec p Nest Edge)as(prev&I&Fit&_).
destruct(Ylv _ _ _ _ _ Nest p prev I)as(Above&Fp).
pose proof(YgYT en u ev rec p h(w2n b)Cb Fetch M Fr Fp
(YcD s ev rec Live)Gap ltac:(lia)H Max
(conj(proj1 Live)(conj(proj1(proj2 Live))Out))Call)as Su.
exact(proj2(proj2(Ye1K u t ev rec p(f_equal(@Yy _)End)Su))).
Qed.
End Qbb3.

Module Qbb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmw QMM Qok Qb6 Qbaz Qbb0 QY Qd3 QgA Qh7 Qj8 Qfb QaJ QZ Qap QfN QbY QaF QaO QQ QbP Qbm Qcu Qcg Qoy QmS QN Q89 Qi5 Qi8 QoN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

 
Lemma YgYV(s t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yyw s tail ->
Ya3 t ev rec ->Yeb s t ev rec ->
Yb6 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
YoR bs tx msg fence first s ->YoR bs tx msg fence first t.
Proof.
intros C N Full(Et&Ct&_)Obs Pres Msg Words Saved.
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Ypy s t ev rec _ _(proj2(proj2 C))
(proj1(YpO _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypg s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YgYM s t ev rec tail root stack bs tx msg fence first C
(conj Et(conj Ct Sp))N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(YgYK root stack ev rec tail rec p N Edge)as(prev&I&Fit&_).
destruct(Ylv _ _ _ _ _ N p prev I)as(Above&_&Top&_).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)].
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Words;cbn in Off;lia.
Qed.

Lemma YzZ ev rec i:
YH ev ->w2n rec+104<=w2n ev ->(i=72 \/i=80) ->
YLE ev(rec+n2w i)%w/\YeC ev rec(rec+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(R:forall j,j<=80 ->w2n(rec+n2w j)%w=w2n rec+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite R,E in Eq by lia;lia.
- rewrite R by lia;lia.
- intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite R,E in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !R in Eq by lia;lia.
Qed.

Lemma YgYW(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
(Yuc s op \/YtV s op) ->
eval s Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,s)=(None,t) ->
YoR bs tx msg fence first s ->YoR bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Short Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD s ev rec Live)as Low.
assert(Bank:Ydw s t ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfg5 s t ev rec op E Fetch M Fr Gap Live Run).
- unfold YF in Active;rewrite Ev in Active;injection Active as<-.
exact(Yg43 s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(Yesr s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(Yesk s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys&W).
refine(YgYV s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros owns R;exact(YiS s t bs tx msg fence first owns R D Byte Keys W).
- destruct Rt as(h&_&_&_&_&_&Max&_&_&_&Msg&Bound&_).
change(w2n h<=scratchStart)in Max.
intros i I;unfold Yj;apply W;assert(i<=160)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(YzZ ev rec i Fr Gap I)as(A&B).
exact(proj2(Yfg7 s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run)_ A B).
Qed.

Import QaX Qc4 Qb4 Qak Qac QJ Qat Qbe Qav QaE Qbb3 QbR9 Qdg QbRo QQT QnH.
Definition Yq0(s t:S)k(R:S->word 8->Prop):Prop:=
YbS s t k \/exists pc(op:word 8)u,let en:=Ybm(Ya5 s)pc in
eval s(Yba(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\
reached YV s YA en/\evaluate(YA,en)=(None,u) /\
Yl t=Yl u/\R en op.

Definition YgYX(en:S)(op:word 8):Prop:=
List.In(w2n op)YfUm/\~Yuc en op/\~YtV en op.

Theorem YgYY(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbR start s ->Y8 s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->
YoR bs tx msg fence first s ->
~YoR bs tx msg fence first(dec_clock t) ->Yq0 s t k YgYX.
Proof.
intros M Sep Bank Arena Run Work Saved Bad.
assert(Stop:~YoR bs tx msg fence first t)
by(intro Keep;exact(Bad(YIN bs tx msg fence first t(dec_clock t)eq_refl Keep))).
destruct(classic(YbS s t k))as[Finish|Go];[now left|right].
destruct(YgYU start s t bs pl rows n bo arr tx log buf address msg fence first lo k
M Sep Arena Run Work Saved)as[[Clean|(pc&op&Pc&Fetch&Other)]|Keep];try contradiction.
destruct(YnJ s t k(proj1 M)Run Work)as[Finish|(q&u&byte&j&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybm(Ya5 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(YlR _ _ _ _ k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End(conj(YgDO op Other)_)))))).
assert(Reject:~(Yuc en op \/YtV en op)).
{ intro Early;apply Stop;apply(YIN bs tx msg fence first u t End).
exact(YgYW start en u bs pl rows n bo arr tx log buf address msg fence first lo op M
(YzH start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(YtU start s en eq_refl(N.le_refl _)Bank)Sep)
Early Fetch Call(YIN bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E))).
Qed.
End Qbb4.

Module Qbb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qdg Qyn QcZ QY QgA Qh7 QZ QbY QaF Qh9 QbP Qcm Qju Qba Qi8 QoN.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Definition YgYZ(before:S):Prop:=
exists child rec parent prev message rest,
YaK before child rec((parent,prev)::rest) /\
YiQ before rec parent prev(n2w 2)message/\
Yj before child 112<>panSem.Word message.

 
Definition creation_pairs(s:S) (frames:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)frames ->Yj s r 16=panSem.Word(n2w 2) ->
Yj s p 112=Yj s r 40.

Definition Yxg(s:S):Prop:=
forall ev rec tail,YaK s ev rec tail ->creation_pairs s((ev,rec)::tail).

Lemma YgYa s:Yxg s ->~YgYZ s.
Proof.
intros Keep(e&r&p&prev&m&tail&C& (_&_&Tag&Msg) &Bad).
apply Bad;exact(eq_trans(Keep e r _ C e r(or_introl eq_refl)Tag)Msg).
Qed.

Lemma YgYb head n:Yze 1 head=Some n ->
Yxg(dec_clock(Yc4 head)).
Proof.
intros Meter ev top tail(A&B&Ch).
destruct(YdZw head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Yls _ e r _ Ch _(spill_root(dec_clock(Yc4 head))e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as<- <-.
change(Yj head r 16=panSem.Word(n2w 2))in T;rewrite Tag in T;discriminate.
Qed.

Lemma YgYc(s:S)ev rec tail:
YaK s ev rec tail ->creation_pairs s((ev,rec)::tail) ->Yxg s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.

Lemma YgYd root stack frames:
nested_frames root stack frames ->forall p r,List.In(p,r)frames ->w2n r+104<=w2n p.
Proof.
intro N;induction N;intros p r[Eq|I];try(injection Eq as<- <-;assumption).
- contradiction.
- exact(IHN p r I).
Qed.

Lemma YgYe(s t:S)ev rec tail root stack:
nested_frames root stack((ev,rec)::tail) ->
Yeb s t ev rec ->Yj t ev 112=Yj s ev 112 ->
creation_pairs s((ev,rec)::tail) ->creation_pairs t((ev,rec)::tail).
Proof.
intros N Obs Msg Old.
pose proof(proj1(YpO _ _ _ _ _ N))as Links.
intros p r I Tag.
assert(Keep:forall i,List.In i YayD ->Yj t r i=Yj s r i)
by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag by(cbn;tauto);rewrite Keep by(cbn;tauto).
refine(eq_trans _(Old p r I Tag)).
destruct I as[Eq|InTail];[injection Eq as<- <-;exact Msg|].
destruct(Ylv _ _ _ _ _ N p r InTail)as(Above&_&Roof&_).
pose proof(YgYd _ _ _ N p r(or_intror InTail)).
pose proof(YgYd _ _ _ N ev rec(or_introl eq_refl)).
change scratchEnd with 2965299200 in Roof.
unfold Yj;apply Obs;split.
- right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YgYf(s t:S)ev rec tail root stack:
spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->
YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
Yeb s t ev rec ->Yj t ev 112=Yj s ev 112 ->
creation_pairs s((ev,rec)::tail) ->Yxg t.
Proof.
intros Chain N A R Obs Msg Old.
pose proof(proj1(YpO _ _ _ _ _ N))as Links.
apply(YgYc t ev rec tail(conj A(conj R(Ypy s t ev rec _ _ Chain Links Obs)))).
exact(YgYe s t ev rec tail root stack N Obs Msg Old).
Qed.

Lemma creation_pop(s t:S)child top parent prev tail root stack:
YaK s child top((parent,prev)::tail) ->
nested_frames root stack((parent,prev)::tail) ->
YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
Yeb s t parent prev ->Yj t parent 112=Yj s parent 112 ->
Yxg s ->Yxg t.
Proof.
intros C N A R Obs Msg Old.
refine(YgYf s t parent prev tail root stack _ N A R Obs Msg _).
- destruct C as(_&_&Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub.
- intros p r I;exact(Old child top _ C p r(or_intror I)).
Qed.

 
Lemma YgYg(s t:S)ev rec tail root stack child top:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YaK t child top((ev,rec)::tail) ->
Yeb s t ev rec ->Yj t ev 112=Yj s ev 112 ->
(Yj t top 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t top 40) ->
Yxg s ->Yxg t.
Proof.
intros C N Ct Obs Msg New Old.
apply(YgYc t child top _ Ct).
intros p r[Eq|I];[injection Eq as<- <-;exact New|].
exact(YgYe s t ev rec tail root stack N Obs Msg(Old ev rec tail C)p r I).
Qed.

Lemma YgYh(start s t:S)child top parent prev tail:
YbR start s ->YaK s child top((parent,prev)::tail) ->
YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
Yeb s t parent prev ->Yj t parent 112=Yj s parent 112 ->
Yxg s ->Yxg t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(creation_pop s t child top parent prev tail root stack0 Chain Sub).
Qed.
End Qbb5.

Module Qbb6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmw QMM Qok Qb6 Qbaz Qbb0 QY Qd3 QgA Qh7 Qj8 Qfb QaJ QZ Qap QfN QbY QaF QaO QQ QbP Qbm Qcu Qcg Qoy QmS QN Q89 Qi5 Qi8 QoN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Import QaX Qc4 Qb4 Qak Qac QJ Qat Qbe QaE Qbb4 QbaA QbaB QbaD Qbb5 QbR9 Qdg QbRo QQT QnH.

Import Qba QjZ.
Lemma creation_frame(s t:S):Yl t=Yl s ->Yxg s ->Yxg t.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
pose proof(Yip t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold creation_pairs,Yj;rewrite Mem;exact(Keep ev rec tail(conj A(conj B Sp))).
Qed.

Definition YgYi(s t:S):Prop:=
exists pc(op:word 8)u,let en:=Ybm(Ya5 s)pc in
eval s(Yba(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\
reached YV s YA en/\evaluate(YA,en)=(None,u) /\
Yl t=Yl u/\YgYX en op.

Lemma YgYj(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
Yxg s ->~Yxg(dec_clock t) ->
YbS s t k \/YgYi s t.
Proof.
intros M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) & (Own&Rt&_) &_)Run W Old Bad.
destruct(classic(YbS s t k))as[Finish|Go];[now left|right].
destruct(YnJ s t k(proj1 M)Run W)as[Finish|(pc&u&op&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
set(en:=Ybm(Ya5 s)pc)in*.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD s ev rec Live)as Low.
assert(Block:Ydw en u ev rec ->Yj u ev 112=Yj s ev 112 ->False).
{ intros(((A&R&_) &_) &Obs)Msg;apply Bad.
apply(creation_frame u(dec_clock t)End).
exact(YgYf s u ev rec tail root stack Spill Nest A R Obs Msg(Old ev rec tail(conj Ev(conj Cur Spill)))). }
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(YlR _ _ _ _ k pc(proj1 M)(reached_root _ _)Run W Go Pc)
(conj Call(conj End _))))).
split.
- destruct(YpZ(w2n op))eqn:Test;[exfalso|exact(YgDO op Test)].
destruct Rt as(hp&_&_&_&H&_&Max&_).
apply(Block(Ye3u en u ev rec hp(w2n op)Test Fetch M Fr Low Gap H Max Live Call)).
exact(proj1(proj2(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Test Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call))).
- enough(Reject:~(Yuc en op \/YtV en op))
by(exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))).
intro Short;refine(Block _(proj1(proj2(YgWl en u ev rec op Short Fetch M Fr Gap(proj1 Xs)Call)))).
destruct Short as[E|(other&Active&Test)].
+exact(Yfg5 en u ev rec op E Fetch M Fr Gap Live Call).
+change(YF s other)in Active;unfold YF in Active;rewrite Ev in Active;injection Active as<-.
exact(Yg43 en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qbb6.

Module Qbb7.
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

Import QIF Qbb6 Qbb5 QbVz Qb6 Qbaz Qbb4 QbXJ Qtz QY QgA QrX QZ QfN QbY QaF QbP Qcg Qac Qbj QN Qaq QaQ Qad QlF QeP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition YB1 bs tx msg fence first(s:S):Prop:=
Yvv s msg bs/\Yga s tx/\
YoR bs tx msg fence first s/\Yxg s.

Lemma YgYk bs tx msg fence first(s t:S):
Yl t=Yl s ->YB1 bs tx msg fence first s ->YB1 bs tx msg fence first t.
Proof.
intros Frame(Loc&Marks&Saved&Links).
refine(conj _(conj(proj2(Ygy s t tx msg Frame)Marks)
(conj(YIN bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold YF in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
unfold Yyc,Yj;rewrite(f_equal(@memory _ _)Frame:memory t=memory s);exact(Loc ev Act).
Qed.

 
Lemma YgYl(s t:S)tx hp:
Yo t hp ->w2n tx+72<=w2n hp ->w2n hp<=scratchStart ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Yga s tx ->Yga t tx.
Proof.
intros Hp Bound Hi Key Dom Be Words(A&B).
assert(Pass:forall spec,record_offset spec<=56 ->YfW s tx spec ->YfW t tx spec).
{ intros spec Small(h&r&H&Slot&Tr).
assert(He:Yo s hp)by(unfold Yo;rewrite<-Key;exact Hp).
pose proof(Yc0 s hp h He H)as Eq;subst h.
exists hp,r;split;[exact Hp|split].
- unfold Yj;rewrite Words;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- refine(Yep s t hp r Tr Dom Be _).
intros b len a Seg Cell;apply Words.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YB in Cell;lia. }
split;[apply Pass;[cbn;lia|exact A]|apply Pass;[cbn;lia|exact B]].
Qed.

Lemma YgYm(s t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yyw s tail ->
Ya3 t ev rec ->Yeb s t ev rec ->
Yb6 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
Yj t ev 112=Yj s ev 112 ->(Yga s tx ->Yga t tx) ->
YB1 bs tx msg fence first s ->YB1 bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark(Loc&Marks&Saved&Links).
pose proof St as(A&B&_).
refine(conj _(conj(Mark Marks)(conj
(YgYV s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved)
(YgYf s t ev rec tail root stack(proj2(proj2 C))N A B Obs Slot(Links ev rec tail C))))).
intros e E;unfold YF in E,A;rewrite A in E;injection E as<-.
destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&K&Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj K Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans(Obs _ _)Field);split;[right;exact High|].
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
intro Eq;rewrite Eq,Yq in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qbb7.

Module Qbb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QMM Qd3 QgF QZ Qap Qb3 QkM QY.
Import Parameters.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yj9(s:S)ev rec i:
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
(i=112) ->let a:=(ev+n2w i)%w in
YlN ev rec a/\YeC ev rec a/\YLE ev a/\
w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.
End Qbb8.

Module Qbb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmw Qeo Qqm Qgl Qe2 QY QT Qd9 QA5 QtM QZ Qap QbU QkD QpU Qbu QaF QaU Qbq QQ Qbm QeF QkF Qad4 QdL Qd4 Qab QjR Qcg Qao QJ Qbw Qag Qkr QN QD8 QeV Qam.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem YgYn {F}(s t:state 64 F)ev rec r:
mapped s ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Ygq s ev ->
Yuo s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall off,off<=96 ->Yj t rec off=Yj s rec off.
Proof.
intros M Fr Ev Gap(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&High&Hptr&Bottom&Floor&Ordered&Top)
(b&c&cursor&B' &C' &T&Ceiling&Side)Width Run Flow off Small.
rewrite B in B';injection B' as<-;rewrite Cap in C';injection C' as<-.
rewrite Hptr in T;injection T as<-.
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yq;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo&Hi&Al);assert(Fr:YH ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YdD6 ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
*unfold Ylw;destruct Side;[right|left];lia.
*apply Free;cbn;auto.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDB s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Definition saved_observation(ev rec a:word 64):=(exists off,off<=96/\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma YgYo ev rec a:w2n rec+104<=w2n ev ->saved_observation ev rec a ->YaxR ev a.
Proof.
intros Gap[(off&L& ->)|Hi];[left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma YgYp {F} stmt(s:state 64 F)ev rec a value:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->
forall site f args,YcH f=true ->YN site f args ->
YcE stmt s(fun x=>Y0X x ev rec/\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words&Old)Enter Body Good.
split;[exact(Ye14 stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YTL;[exact(YgYo ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Ywf _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YBA p en ev _ _ a(proj1 Mx)Ex(YyU _ _ Globals)
(Ywf _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(YgR p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QD8.YE2 L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YCi en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp rv Ex Read Body)as(_&_&K);exact(K a(Away 16 ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YOG en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;destruct Watch as[(off&Small& ->)|High].
+exact(YgYn en z ev rec o Mx Fr Ex Gap St Bank Width Body Good off Small).
+exact(YdFE en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem YgYq {F}stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Y0X s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
forall a,saved_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>Y0X x ev rec/\memory x a=memory s a).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Old);split;[split;[exact(YhZ x y ev rec Eq Stack)|split;[exact(Ydh3 x y ev rec Eq Bank)|exact(ProofBatch0067.QA5.Ye0u x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(Yup stmt s P Transfer _(YoW stmt s P Transfer YcH
(YgYp stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End Qbb9.

Module QbbA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QaB Qbb8 QbXr Qbb9 Qe2 QFZ QY QT Qa3 QqM Qj8 Qb3 QcA QZ Qap QaK QaG QbU Qak Qbh QDW Q0y QbDI Qbq QpW QQ QeF Qhz Qrj Qab Qbn Qac Qag Qa62 QoA QN QEo QkM Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalRefund.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).

 
Definition YvU(s t:S):Prop:=
Ydw s t ev rec/\
Yj t ev 112=Yj s ev 112/\
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) /\
memaddrs t=memaddrs s/\be t=be s/\
(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).

Lemma Ywv s t u:YvU s t ->YvU t u ->YvU s u.
Proof.
intros((_&O) &A&B&D&E&G&L)((X&O') &A' &B' &D' &E' &G' &L').
exact(conj(conj X(fun a H=>eq_trans(O' a H)(O a H)))(conj(eq_trans A' A)
(conj(fun i H=>eq_trans(B' i H)(B i H))(conj(eq_trans D' D)(conj(eq_trans E' E)
(conj(fun k H=>eq_trans(G' k H)(G k H))(fun a H=>eq_trans(L' a H)(L a H)))))))).
Qed.

Lemma YJw s t:Yl t=Yl s ->Yay s ev rec ->YvU s t.
Proof.
intros F Live.
pose proof(f_equal(@memory _ _)F:memory t=memory s)as Mem.
refine(conj(Yrf s s t ev rec(f_equal(@Yy _)F)(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj(f_equal memaddrs F)(conj(f_equal be F)(conj _ _)))))).
- unfold Yj;now rewrite Mem.
- unfold Yj;now rewrite Mem.
- now rewrite(f_equal globals F:globals t=globals s).
- now rewrite Mem.
Qed.

Lemma YgYr stmt s t fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->
Yay s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->YvU s t.
Proof.
intros Check M Live Run Flow.
destruct(Yj9 s ev rec 112 Fr Gap Live eq_refl)as(Cls&_&_&_&_&Apart&_).
destruct(Ys5 stmt s t ev rec fuel r Check M Fr(proj1 Live)Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(YMp s t s ev rec stmt fuel r Check M Fr Gap(conj Live(fun _ _=>eq_refl))Run Flow)
(conj(YfAn stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Cls Run Flow)
(conj _(conj D(conj B(conj _ W)))))).
- intros i I;refine(YgYq stmt s t ev rec fuel r Check M Fr Gap Live Run Flow _ _).
left;exists i;split;[lia|reflexivity].
- intros k I;apply K;apply in_or_app;now right.
Qed.

Lemma YgYs(s t:S):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i Yjv ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
Yay s ev rec ->YvU s t.
Proof.
intros G D B Keep Live.
refine(conj(Yfyl s t s ev rec Fr Gap G Keep(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj D(conj B(conj _ _)))))).
- unfold Yj;apply Keep;intros i I Eq;apply Ydn in Eq;
cbn[Yjv List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia.
- intros i I;unfold Yj;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
cbn[Yjv List.In]in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- now rewrite G.
- intros a H;apply Keep;intros i I;apply Yp5;[exact Fr|cbn[Yjv List.In]in I;lia|lia].
Qed.

Lemma YgYt(s t:S)dst val:
Yvn Yjv dst val=true ->Yay s ev rec ->evaluate(panLang.Store dst val,s)=(None,t) ->YvU s t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb _ _ _ s ev ptr v Safe Ev A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgYs s t(proj2(Ybj _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(YbH _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma YgYu(s t:S):
mapped s ->Yay s ev rec ->evaluate(Ypu,s)=(None,t) ->YvU s t.
Proof.
intros M Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 3)(Ypu)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YgYs s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
intros addr Free;apply Other;apply Free;cbn[Yjv List.In];auto 8.
Qed.


Lemma YgYv(s t:S)flag:
mapped s ->Yay s ev rec ->YgSS s t ev flag ->YvU s t.
Proof.
intros M Live(_&x&last&cm&depth&Site&Run&End&G&K&_).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:YvU s x).
{ apply(YgYs s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ Site)| |exact Live].
intros addr Safe;apply K;intros i I;apply Safe;cbn[Yjv List.In]in*;tauto. }
rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&Final).
destruct(YaD Ypu _ _ _ _ eq_refl Final)as(w&Cond&Push).
pose proof(YgYt x u(Yfn(strlit "ev")64)(Op asm.Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl(proj1(proj1 Wx))A)as Wu.
pose proof(YgYt u v(Yfn(strlit "ev")72)(Op asm.Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A Mx))as Mv.
pose proof(YgYu v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YgYr YIG w last 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)
(proj1(proj1 Ww))Push Logic.I)as Wl.
exact(Ywv _ _ _(Ywv _ _ _(Ywv _ _ _ Wx Wu)Wv)
(Ywv _ _ _ Ww(Ywv _ _ _ Wl(YJw last t End(proj1(proj1 Wl)))))).
Qed.

Lemma YgYw(en mid post fin y:S)flag value:
mapped en ->Yay en ev rec ->YgSS en mid ev flag ->
Yl post=Yl mid ->mapped post ->
evaluate(QDW.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->YvU en y.
Proof.
intros M Live Depth Fp Mp Tail Fy.
pose proof(YgYv en mid flag M Live Depth)as A.
pose proof(YJw mid post Fp(proj1(proj1 A)))as B.
pose proof(YgYr _ post fin 1 _ started_tail_checked Mp(proj1(proj1 B))Tail Logic.I)as C.
exact(Ywv _ _ _(Ywv _ _ _ A B)(Ywv _ _ _ C(YJw fin y Fy(proj1(proj1 C))))).
Qed.
End LocalRefund.
End QbbA.

Module QbbB.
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

Import QbbA Qbb7 Qok Qbb4 QY Qah Qd9 QeZ Qd3 Qf4 QgA Qqx Qh7 Qfb QaJ QZ QbF QfN QbY QaF QQ QbP Qac Qoy QoA QmS QN Qi8 Qgy Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




 
Lemma YgYx(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
YfA start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
Yeb s t ev rec ->
Yj t ev 112=Yj s ev 112 ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
YB1 bs tx msg fence first s ->YB1 bs tx msg fence first t.
Proof.
intros(((B&Xs) &_) & (owns&Rt&_) &_)A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e&r&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
unfold YF in Ev,Et;rewrite Et in Ev;injection Ev as<-.
rewrite Ct in Cur;injection Cur as<-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l&X) &_).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct Rt as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:YaK s ev rec tail).
{ exact(conj A(conj C(Ypy t s ev rec _ _ Spill
(proj1(YpO _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:Yyw s tail).
{ refine(YfAO t s root stack ev rec tail hp N Full Hp(eq_sym Dom)_ _ _).
- intros low(h&PH&Bound);exists h;rewrite<-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(YgYm s t ev rec tail root stack bs tx msg fence first Chain N Prev(proj1 Live)Obs _ _ Extra Ptr
(YgYl s t tx hp Hp ltac:(lia)Hi Key Dom Be Low)Old).
- intros region R;exact(YiS s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.

 
Lemma YgYy(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yl z=Yl s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(YvR,z)=(None,u) ->Yl t=Yl u ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo t ->
exists ev rec,YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
YvU ev rec s t.
Proof.
intros M Z Err Call T Post.
pose proof Post as(((B&_) &_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur& (ew&Empty) &_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcD t ev rec Live)as Lo.
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact M).
destruct(Yhs z u exn(proj1 Mz)Err Call)as(err&ls&last&v&_&Arg&Body&End).
set(en:=set_locals ls(dec_clock z))in*.
assert(E:Yl en=Yl s)by exact Z.
assert(Fin:Yl t=Yl last)by exact(eq_trans T End).
pose proof(f_equal globals Fin:globals t=globals last)as FT.
pose proof(f_equal globals E:globals en=globals s)as FE.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty"] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ymy,en)(proj1 Mz)_ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);rewrite<-FT;exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);now rewrite<-FT).
assert(Em:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);now rewrite<-FT).
destruct(Ytt en last ev rec err v Mz Em A Fr C Lo Gap Arg Body)as(Keys&Words).
destruct(YnI en last ev rec err v[]eq_refl Mz Em A C Fr Gap Arg Body)as(_&Away).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
assert(Dom:memaddrs t=memaddrs s)by(now rewrite(f_equal(@memaddrs _ _)Fin:memaddrs t=memaddrs last),D,(f_equal(@memaddrs _ _)E:memaddrs en=memaddrs s)).
assert(Be:be t=be s)by(now rewrite(f_equal(@be _ _)Fin:be t=be last),Byte,(f_equal(@be _ _)E:be en=be s)).
assert(Glob:forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite FT,<-FE;exact(Keys k I). }
assert(Low:forall a,w2n a<scratchStart ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Words. }
assert(High:forall a,YeC ev rec a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Away. }
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Obs:Yeb s t ev rec).
{ intros a(Watch&Done);apply High;split;[|exact Done].
intros i I;apply YTL;[exact(Y9V ev rec a Gap Watch)| |].
- change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;lia. }
unfold YF in A;rewrite FE in A,C.
exists ev,rec;refine(conj A(conj C(conj(conj Live Obs)(conj _(conj _(conj Dom(conj Be(conj Glob _)))))))).
3:{ intros a B;apply Low;lia. }
2:{ intros i I;exact(High _(proj2(YzZ ev rec i Fr Gap I))). }
- unfold Yj;apply High;split.
+intros i I Eq;apply Ydn in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YgYz(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
YfA start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YvU ev rec s t ->YB1 bs tx msg fence first s ->YB1 bs tx msg fence first t.
Proof.
intros Post A C((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(YgYx start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.

Lemma YgZ0(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yl z=Yl s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(YvR,z)=(None,u) ->Yl t=Yl u ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YB1 bs tx msg fence first s ->YB1 bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(YgYy start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Call T Post)as(ev&rec&A&C&W).
exact(YgYz start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.
End QbbB.

Module QbbC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdZ QY QU QOr QjE Qk5 QN.
Open Scope N_scope.

Definition YgZ1 {F}(en:state 64 F)ev pm:Prop:=
exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\
(recipient=(ev+n2w 240)%w \/Yj en pm 32=panSem.Word recipient).

Lemma YgZ2 {F}(s:state 64 F)op ev pm vs p ls rt:
(op=244 \/op=250) ->Ya s(strlit "msg")pm ->
(op=250 ->Ya s(strlit "to")(ev+n2w 240)%w) ->
extra.OPT_MMAP(eval s)(fst(Ykw(Yot op)))=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
YgZ1(set_locals ls(dec_clock s))ev pm.
Proof.
intros Op PM To Eval L.
assert(Fourth:List.nth_error(fst(Ykw(Yot op)))4=Some
(if op=?244 then panLang.Load One(increment(strlit "msg")(n2w 32))else Var Local(strlit "to")))
by(destruct Op as[->| ->];reflexivity).
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFQ in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(QdZ.mmap_nth _ _ _ _ _ Eval Fourth)as(rv& [= <-] &Value).
destruct Op as[->| ->].
- right;change(eval s(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord recipient))in Value.
cbn[eval]in Value;rewrite(Ybd _ _ _ _ PM)in Value.
cbn[ValWord mem_load mem_load_f]in Value.
destruct(classical_dec _)in Value;destruct(is_wf_shape _ _)in Value;try discriminate Value.
injection Value as H;exact H.
- left;specialize(To eq_refl);change(Ya s(strlit "to")recipient)in Value.
unfold Ya in*;rewrite To in Value;now injection Value.
Qed.
End QbbC.

Module QbbD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbNb QY Q6n QT QU Qjd QZ Qap QaF Qf5 QaN QQ QjE QQZ Qbn Qqn Qk5 QN Qc0 QhR QAh QlX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YgZ3 {F} ev name tgt(u:state 64 F)n:
forall p tail s bound,paid_chain n p=Some tail ->caller_path Yg6 tgt u p s ->
mapped s ->YH ev ->YF s ev ->
(bound=true ->Ya s name(ev+n2w 240)%w) ->
exists z,caller_path Yg6 tgt u tail z/\mapped z/\YF z ev/\
(forall a,Yg0D ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>
destruct(YrE f)as[cost|]eqn:Price;[|discriminate Cut];
assert(Off:Yg6(DecCall key sh f args q)=false)by
(cbn[Yg6];destruct(bool_decide(f=strlit "generic_call"))eqn:Bad;[|reflexivity];apply bool_decide_spec in Bad;rewrite Bad in Price;discriminate Price);
destruct(Yb54 _ _ _ _ _ _ _ _ _ Off Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);
set(y:=set_var key val(set_locals(locals s)mid))in*;
assert(Bind:YxA s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(Yg0E s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);
pose proof(YdFe name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y(YdFd name bound key f)Cut Next(YQ _ _ _ _ Run M)Fr Ey Track)
as(z&PathZ&Mz&Ez&KeepZ&KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.

Definition YgZ4 op:=match Yot op with Dec _ _ _ q=>q|p=>p end.

Lemma YgZ5 op:(op=244 \/op=250) ->
paid_chain 7(Yh(Yaz op))=Some(Yot op) /\
Yot op=Dec(strlit "msg")One(Ygk 112)(YgZ4 op) /\
spine_keeps(strlit "msg")Yg6(YgZ4 op)=true/\
(op=250 ->scanned_to(strlit "to")7(Yh(Yaz op))false=true/\
spine_keeps(strlit "to")Yg6(YgZ4 op)=true).
Proof. intros[->| ->];vm_compute;repeat split;intros;try reflexivity;discriminate. Qed.

Lemma YgZ6 ev:YH ev ->Yg0D ev(ev+n2w 112)%w.
Proof.
intros(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia.
- left;rewrite Yq by lia;lia.
Qed.

Lemma YgZ7 {F}(h u:state 64 F)ev op tgt:
(op=244 \/op=250) ->mapped h ->YH ev ->YF h ev ->
caller_path Yg6 tgt u(Yh(Yaz op))h ->
exists pm,Yj h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\
(op=250 ->Ya u(strlit "to")(ev+n2w 240)%w).
Proof.
intros Op M Fr Ev Path.
destruct(YgZ5 op Op)as(Cut&Sh&KeepMsg&Scan).
destruct(YgZ3 ev(strlit "to")tgt u 7 _ _ h false Cut Path M Fr Ev ltac:(discriminate))
as(z&Here&Mz&Ez&Keep&Mask).
rewrite Sh in Here.
destruct(YUg _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yj h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yj z ev 112=panSem.Word pm)by(unfold Yj;rewrite Keep by exact(YgZ6 ev Fr);exact Ptr).
rewrite(YeI z ev 112 pm Ez(Ycf z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
exists pm;split;[reflexivity|split].
- unfold Ya;rewrite(YelV _ _ _ _ _ _ Rest KeepMsg);apply YfS1.
- intro Static;destruct(Scan Static)as(Test&Kept).
unfold Ya;rewrite(YelV _ _ _ _ _ _ Rest Kept).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Mask Test).
Qed.
End QbbD.

Module QbbE.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbC QbbD Qch QC2 QjP QY QT QU Qap QaF QOr Qf5 QDW QaN QQ QjE Qaw Qab QaE QoU QJ Qac Qag Qk5 Qa7 QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.


Theorem YgZ8 {F} op(p:prog 64)(s t:state 64 F)ret:
p=Yh(Yaz op) ->(op=244 \/op=250) ->fst(Ykw p)=fst(Ykw(Yot op)) ->
prefix_target Yg6[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag post fin,evaluate(YdK p,s)=(None,pre) /\Yy pre=Yy en/\
reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
(forall ev,YH ev ->YF s ev ->exists pm,Yj s ev 112=panSem.Word pm/\YgZ1 en ev pm) /\
Yl7 en/\ (flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
Yl post=Yl mid/\mapped post/\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Decl Kind Actual Cut M Run.
destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Yl7(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Yll _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdFS op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[|split;[exact Q|split]]]]]].
- intros ev Fr Active.
rewrite Decl in Path.
destruct(YgZ7 s site ev op _ Kind M Fr Active Path)as(pm&Slot&Key&To).
exists pm;split;[exact Slot|].
rewrite Actual in Args;rewrite(Yll _ _ _ _ Site),(proj1 M)in Look.
exact(YgZ2 site op ev pm vs _ ls rt Kind Key To Args Look).
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.
End QbbE.

Module QbbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbbA QbXw QY Qk4 QqM Qx7 Qb3 QZ Qap Qak Qbh Q0y QbDI QpW QQ Qe8 Qrj Qab QN Qkl QbDM Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Raised.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).

Lemma YgZ9(s t:S)err:
mapped s ->Yay s ev rec ->
evaluate(YPE,s)=(Some(Exception evm_tag err),t) ->YvU ev rec s t.
Proof.
intros M Live Run;rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t err(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t err(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(YgYt ev rec Fr Gap s u(Yfn(strlit "ev")64)(Op asm.Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Live A)as Wu.
pose proof(YgYt ev rec Fr Gap u v(Yfn(strlit "ev")72)(Op asm.Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(YgYu ev rec Fr Gap v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YgYr ev rec Fr Gap YIG w t 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)
(proj1(proj1 Ww))Push eq_refl)as Wl.
exact(Ywv ev rec _ _ _(Ywv ev rec _ _ _ Wu Wv)(Ywv ev rec _ _ _ Ww Wl)).
Qed.

Lemma YgZA(s t:S)err:
mapped s ->Y8 s ->Yay s ev rec ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->YvU ev rec s t.
Proof.
intros M Ga Live Run.
pose proof Live as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfSo s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Wu:YvU ev rec s u).
{ apply(YgYs ev rec Fr Gap s u Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ At)| |exact Live].
intros addr Safe;apply Mem;intros i I;apply Safe;cbn[Yjv List.In]in*;tauto. }
enough(W:YvU ev rec u last).
{ exact(Ywv ev rec _ _ _ Wu(Ywv ev rec _ _ _ W(YJw ev rec last t End(proj1(proj1 W))))). }
destruct Cases as[->| ->];[exact(YgZ9 u last err Mu(proj1(proj1 Wu))Branch)|].
assert(Gu:Y8 u)by(unfold Y8,YaL in*;rewrite Gl;exact Ga).
pose proof(proj1(proj1 Wu))as Sx.
assert(Ar:child_arena u rec).
{ destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) &
(b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgSb u last rec err Mu Gu Ar Branch)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom&_&Be&_).
refine(conj(Yfyx u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch)
(conj _(conj _(conj Dom(conj Be(conj _ _)))))).
- unfold Yj;apply Words;right;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold Yj;apply Words;right;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros a H;apply Words;left;lia.
Qed.
End Raised.
End QbbF.

Module QbbG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbE QbbC QbbF Qav QaJ QZ QD6 Qbb5 QbbB Qbb7 QbbA QbWQ Qok QbVz QbXr Qb8 QY QT Qb3 Qap Qbh QaF Qf5 QDW Q7S QaN QQ QjE Qbm Qab QjZ QoU QJ Qac Qag Qk5 QN Qkl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition YgZB bs tx msg fence first(s:S):Prop:=
YB1 bs tx msg fence first s/\
exists ev rec,YH ev/\w2n rec+104<=w2n ev/\Yay s ev rec.

Lemma YgZC bs tx msg fence first(s t:S):
Yy s=Yy t ->memaddrs t=memaddrs s ->be t=be s ->
YgZB bs tx msg fence first s ->YgZB bs tx msg fence first t.
Proof.
intros Eq D B(Old&e&r&Fr&Gap&Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
destruct Old as(Loc&Marks&Saved&Links).
refine(conj _(conj(Y5x s t tx(eq_sym Eq)D B Marks)(conj _ _))).
+intros ev A;unfold YF in A;rewrite Gl in A.
unfold Yyc,Yj;rewrite Mem;exact(Loc ev A).
+intros rec p(ev&top&tail& (A&C&Ch) &Edge).
rewrite Gl in A,C.
pose proof(Yip t s _ _ _(eq_sym Mem)Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj(conj A(conj C Sp))Edge)))))as((L&Out&Res) &Target).
split;[|unfold Yyc,Yj;rewrite Mem;exact Target].
split;[exact(Ynu s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold Yj;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above&owns&Rt&O).
exact(conj Above(ex_intro _ owns(conj(YR3 s t _ _ _ _ _ _ Rt(eq_sym Eq)D B)O))).
+intros ev top tail(A&C&Ch);rewrite Gl in A,C.
unfold creation_pairs,Yj;rewrite Mem.
exact(Links ev top tail(conj A(conj C(Yip t s _ _ _(eq_sym Mem)Ch)))).
- exists e,r;exact(conj Fr(conj Gap(Yer s t e r(eq_sym Eq)Stack))).
Qed.

 
Definition YgZD bs tx msg fence first(h y:S)op:Prop:=
let body:=Yh(Yaz op)in
exists pre en mid flag,evaluate(YdK body,h)=(None,pre) /\
Yy pre=Yy en/\reached body h Ybn en/\
evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\
(forall ev,YH ev ->YF h ev ->exists pm,Yj h ev 112=panSem.Word pm/\YgZ1 en ev pm) /\
Yl7 en/\
(~YgZB bs tx msg fence first pre \/
(flag=ValWord(n2w 1) /\Yl y=Yl mid/\YgZB bs tx msg fence first en/\
~YB1 bs tx msg fence first mid)).

Lemma YgZE(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) ->
Yl y=Yl t ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~YB1 bs tx msg fence first y ->YgZD bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=Yh(Yaz op))in*.
assert(Args:fst(Ykw body)=fst(Ykw(Yot op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yg6[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw body))QDW.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YgZ8 op body h t value eq_refl Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&Call&Recipient&Qg&One&Fp&Mp&Tail&End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(YgZB bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(YgZC bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbh.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(YgYk bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C& (empty&Empty) &_).
pose proof(YgST en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
destruct(YgYw ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))
as((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(YgYx start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.

Definition YgZF bs tx msg fence first(h t:S)op exn:Prop:=
let body:=Yh(Yaz op)in
let err:=Some(Exception(strlit "EvmErr")exn)in
(evaluate(YdK body,h)=(err,t) /\~YgZB bs tx msg fence first t) \/
exists pre en mid,evaluate(YdK body,h)=(None,pre) /\
Yy pre=Yy en/\reached body h Ybn en/\
Yl7 en/\evaluate(Ybn,en)=(err,mid) /\
Yl t=Yl mid/\~YgZB bs tx msg fence first pre.

Lemma YgZG(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached(Yh(Yaz op))h Ybn en ->Y8 en) ->
Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(YvR,z)=(None,u) ->Yl y=Yl u ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~YB1 bs tx msg fence first y ->YgZF bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(YQ _ _ _ _ Run M)as Mt.
set(body:=Yh(Yaz op))in*.
assert(Args:fst(Ykw body)=fst(Ykw(Yot op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yg6[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw body))QDW.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YfSn op body h t exn Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&R&Qg&Call&End)].
- left;split;[exact Early|].
intros(Old&_);apply Bad.
exact(YgZ0 start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(YgZC bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbh.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C&_).
pose proof(YgZA ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YJw ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YgYy start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e&r&Et&Ct&Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev&Cur&_).
unfold YF in Et,Ev;rewrite Ev in Et;injection Et as<-;rewrite Cur in Ct;injection Ct as<-.
apply Bad;exact(YgYz start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C(Ywv ev rec _ _ _ W(Ywv ev rec _ _ _ Wt Wy))Old).
Qed.
End QbbG.

Module QbbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbad QT QU QbEV QaJ QaX Qb4 Qak Qf5 QbES QQ Qbm QaE Qcu QJ Qac Qiu QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition YxZ(s y:S)(Q:N->S->S->option(result 64)->Prop):Prop:=
exists pc(b:word 8)h t r,let en:=Ybm(Ya5 s)pc in
let op:=w2n b in let body:=Yh(Yaz op)in
eval s(Yba(strlit "ev")0)=Some pc/\
eval en Yaq=Some(ValWord(w2w b)) /\ ~YeJ en b/\
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) /\
reached YV s YA en/\reached YA en body h/\
Yl h=Yl s/\evaluate(body,h)=(r,t) /\Q op h t r/\
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YvR,z)=(None,u) /\Yl y=Yl u)).

Lemma YgZH(x y:S):mapped x ->YTB x y ->YxZ x y(fun _ _ _ _=>True).
Proof.
intros M(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End).
set(s:=Ybm(Ya5 x)pc)in*.
set(op:=w2n b)in*.
change(mapped s)in M.
assert(K:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by tauto.
destruct(YaN YI YA s)as(j&W).
pose proof(YiO _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
destruct(Yhj s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZr _ s _ z op rv C Cen Hop DL Run)|exact(YfZY _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exists pc,b,h,t,(Some(panSem.Return v)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
left;exists v;split;[reflexivity|now rewrite End].
- assert(Body:exists h t,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZs _ s _ z op exn C Cen Hop DL Run)|exact(YfZZ _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
exists pc,b,h,t,(Some(Exception(strlit "EvmErr")exn)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.

Import Qbb7 QbbB Qok Qag.

Import QbbG Qkl Qav Qaa.

Definition YgZI bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=
let P:=YB1 bs tx msg fence first in
P h/\~P t/\
((op=244 \/op=250) ->
(exists value,r=Some(panSem.Return value) /\YgZD bs tx msg fence first h y op) \/
(exists exn,r=Some(Exception(strlit "EvmErr")exn) /\YgZF bs tx msg fence first h t op exn)).

Lemma YgZJ(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->YTB x y ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YV x Ybn en ->Y8 en) ->
let P:=YB1 bs tx msg fence first in
P x ->~P y ->YxZ x y(YgZI bs tx msg fence first y).
Proof.
intros M Launch Post Arena P Good Bad.
destruct(YgZH x y M Launch)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr&_&Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(YgYk bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v&_&Fin)|(exn&z&u&_&Z&Err&Catch&Fin)].
- exact(YgYk bs tx msg fence first t y Fin Ok).
- exact(YgZ0 start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
(YQ _ _ _ _ Hr Mh)Z Err Catch Fin Post Ok). }
split;[exact Lost|intro Op].
destruct Suffix as[(v& -> &Fin)|(exn&z&u& -> &Z&Err&Catch&Fin)].
- left;exists v;split;[reflexivity|].
exact(YgZE start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr Fin Post Bad).
- right;exists exn;split;[reflexivity|].
exact(YgZG start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr
(fun en R=>Arena en(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Bad).
Qed.
End QbbH.

Module QbbI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhY QxQ QY QT QU Qap QaF QaN QQ QQZ Qbn Qqn QN QeV Qc0 QhR QAh Qam QlX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbNb.
Fixpoint chain_clear(mark:prog 64->bool) (n:nat)(p:prog 64):bool:=
match n,p with
|O,_=>true
|S k,DecCall _ _ _ _ q=>negb(mark p)&&chain_clear mark k q
|_,_=>false end.

Lemma YgZK {F} mark ev name tgt(u:state 64 F)n:
forall p tail s bound,paid_chain n p=Some tail ->chain_clear mark n p=true ->caller_path mark tgt u p s ->
mapped s ->YH ev ->YF s ev ->
(bound=true ->Ya s name(ev+n2w 240)%w) ->
exists z,caller_path mark tgt u tail z/\mapped z/\YF z ev/\
(forall a,Yg0D ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Clean Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
cbn[chain_clear]in Clean;apply andb_true_iff in Clean as[Off Clean];apply negb_true_iff in Off.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>
destruct(YrE f)as[cost|]eqn:Price;[|discriminate Cut];
destruct(Yb54 _ _ _ _ _ _ _ _ _ Off Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);
set(y:=set_var key val(set_locals(locals s)mid))in*;
assert(Bind:YxA s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(Yg0E s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);
pose proof(YdFe name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y(YdFd name bound key f)Cut Clean Next(YQ _ _ _ _ Run M)Fr Ey Track)
as(z&PathZ&Mz&Ez&KeepZ&KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.
End QbbI.

Module QbbJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbNb Q7r QxQ QY Q6n QT QU Qjd QZ Qap QaF Qf5 QaN QQ QjE Qbn QN Qc0 QhR QAh QbbI QPx Qxg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.



Definition YgZL op:=match YKB op with Dec _ _ _ q=>q|p=>p end.
Definition YgZM op:=match YgZL op with Dec _ _ _ q=>q|p=>p end.

Lemma sender_scan op:(op=241 \/op=242) ->
chain_clear sender_site 8(YeA op)=true/\
paid_chain 8(YeA op)=Some(YKB op) /\
scanned_to(YgJ op)8(YeA op)false=true/\
YKB op=Dec(strlit "msg")One(Ygk 112)(YgZL op) /\
spine_keeps(strlit "msg")sender_site(YgZL op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma YgZN:
spine_keeps(strlit "to")sender_site(YgZL 241)=true/\
YgZL 242=Dec(strlit "to")One YS4(YgZM 242) /\
spine_keeps(strlit "to")sender_site(YgZM 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QbNc.
Definition YgZO {F}(h u:state 64 F)ev(op:N):Prop:=
exists pm to,Yj h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\
Ya u(strlit "to")to/\
(op=241 \/(Yg0D ev(pm+n2w 32)%w ->Yj h pm 32=panSem.Word to)).

Theorem YgZP {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
caller_path sender_site tgt u(YeA op)h ->
YgZO h u ev op.
Proof.
intros Op M Fr Ev Path.
destruct(sender_scan op Op)as(Clean&Cut&Scan&Sh&KeepMsg).
destruct(YgZK sender_site ev(YgJ op)tgt u 8 _ _ h false Cut Clean Path M Fr Ev ltac:(discriminate))
as(z&Here&Mz&Ez&Keep&Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(YUg _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yj h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yj z ev 112=panSem.Word pm)by(unfold Yj;rewrite Keep by exact(Yg0M ev Fr);exact Ptr).
rewrite(YeI z ev 112 pm Ez(Ycf z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
assert(Msg:Ya u(strlit "msg")pm)by(unfold Ya;rewrite(YelV _ _ _ _ _ _ Rest KeepMsg);apply YfS1).
destruct YgZN as(KeepCall&Code&KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _(or_introl eq_refl)))).
unfold Ya;rewrite(YelV _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(YUg _ _ _ _ _ _ _ _ Rest eq_refl)as(rv&ReadTo&Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in*.
assert(Key:Ya x(strlit "msg")pm)by apply YfS1.
unfold YS4 in ReadTo;cbn[eval]in ReadTo;rewrite(Ybd _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as<-.
destruct(Yj z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _(or_intror _)))).
+unfold Ya;rewrite(YelV _ _ _ _ _ _ Tail KeepCode),YfS1.
change(Some(Val(Yj z pm 32))=Some(ValWord to));now rewrite At.
+intro Safe;unfold Yj in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End QbbJ.

Module QH6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qeo Qbg QhY QbVy QCx QOu Qbb9 QSF QbXo QyK QY QT Qon Qd3 QcA QZ Qap QaG QbU QaF QbM QgF Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab Qao QJ Qbw Qag Qbz Qkw Qk5 QN Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Definition record_words(b t:state 64 F) (ptr:word 64):Prop:=
forall i,i<=96 ->Yj t ptr i=Yj b ptr i.

Lemma YgZQ i:i<=96 ->w2n(rec+n2w i)%w+8<=w2n ev.
Proof. intros Small;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. Qed.

Lemma record_store(x z:state 64 F)dst val r:
Yvn[72;184]dst val=true ->YF x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->YaW r ->record_words x z rec.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).

intros j J;unfold Yj;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
intro Eq;pose proof(YgZQ j J)as L;rewrite Eq,Off in L by(cbn in In;lia);lia.
Qed.

Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).

Lemma record_step(e y:state 64 F)f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydr YhW f=true ->YN site f args ->
YcE(YdK(Yh f0))e Inv site f args) ->
Inv e ->evaluate(YdK(Yh f0),e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Kind M Writers Ie Run Flow.
assert(Check:Yj3 Ypt(effect_function Ywq 5)(YdK(Yh f0))=true)
by(destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yle x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YUZ o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypg;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(YAa _ e Inv T0 _(YoW _ _ Inv T0 Ywq _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcH f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgYp _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite<- (W i I);unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(YgZQ i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNl o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Wr Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix&W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfys x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

End Prefix.
End QH6.

Module Q0T.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qeo Qbg QhY QbVy QCx QbXp QOu QH6 Qbb9 QbYC QPx QSF QbXo QxQ QyK QY QT Qon Qd3 QcA QZ Qap QbU Qbr QbM QgF QT3 QD5 Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab Q3O Qao QJ Qbw Qag Qbz Qkw QN Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).

Theorem YgZR(e y:state 64 F)stmt bnd extra special r:
Yj3 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Ywq f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydr YhW f=true \/extra f=true) ->YN site f args ->
YcE stmt e Inv site f args) ->
(forall q,special q=true ->Ypt q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdW stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yle x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YUZ o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypg;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(YAa _ e Inv T0 _(YoW _ _ Inv T0 bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcH f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgYp _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite<- (W i I);unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(YgZQ ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNl o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Ypt q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&W0);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfys x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem YgZS(e y:state 64 F)stmt bnd extra special r:
Yj3 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Ywq f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(Ydr YhW f=true \/extra f=true) ->YN site f args ->
YcE stmt e Inv site f args) ->
(forall q,special q=true ->Ypt q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdW stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Check Class M Writers.
exact(YgZR e y stmt bnd extra special r Check Class M
(fun site f args _=>Writers site f args)).
Qed.

Theorem YgZT(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcE(before_mark YbX(Yh f0))e Inv site f args) ->
Inv e ->evaluate(before_mark YbX(Yh f0),e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgZS e y _ YgTS extra YgTR r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold YgTS in B;apply andb_true_iff in B as[B Ne].
unfold YNc,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGl(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(YgZQ ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Q0T.

Module QJj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qeo Qbg QhY QbVy QCx QbXp QOu QH6 Qbb9 QbYC QPx QSF QbXo QxQ QyK QY QT Qon Qd3 QcA QZ Qap QbU Qbr QbM QgF QT3 QD5 Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab Q3O Qao QJ Qbw Qag Qbz Qkw QN Qam Qav Q0T QXU QbEU QbEW.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).


Definition YgZU(second:bool)f:=
if second then YfZu f else YfZk f||bool_decide(f=strlit "get_account").
Definition creation_writers(second:bool)f:=bool_decide(f=strlit "extend_memory") ||YgZU second f.
Definition creation_prefix(second:bool):=
before_mark Yjh(Yh(if second then guestFn_op_create2 else guestFn_op_create)).
Definition creation_boundary second f:=
(Ywq f&&negb(Ydr YhW f)) ||YfZj f||creation_writers second f.






End Prefix.
End QJj.

Module QbbK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbNc QbVv QbNb QxQ QY QT QU QZ Qap QaF Qm5 QaN QQ Qbm QN QdF Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import QbVw QbbJ Qxg QPx Q7r Qao Qab Qb1I QJ Qbw Qf5 Q6n.
Import extra.

Fixpoint binding_args(mark:prog 64->bool) (q:prog 64):option(list(exp 64)):=
if mark q then match q with DecCall _ _ _ args _=>Some args|_=>None end
else match q with
|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>binding_args mark b
|_=>None end.

Lemma YgZV {F} mark site(x h:state 64 F)q:
caller_path mark site x q h ->binding_args mark q=binding_args mark site.
Proof.
intros Path;induction Path;[reflexivity|..];cbn[binding_args];rewrite H;assumption.
Qed.

Lemma YgZW op(h x:S)ev bs site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
reached(YeA op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcL bs addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_) (pm&addr&Ptr&Safe&Old&Now&Key).
pose proof(binding_spine_path sender_site YgTQ sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgZP h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeA op)=Some args).
{ rewrite(YgZV _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YS4]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YS4 in Av;cbn[eval]in Av;rewrite(Ybd _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yj in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QbbK.
