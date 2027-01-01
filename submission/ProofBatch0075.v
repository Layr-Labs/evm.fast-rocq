From Candidate Require Import ProofBatch0071 ProofBatch0040 ProofBatch0051 ProofBatch0047 ProofBatch0054 ProofBatch0055 ProofBatch0012 ProofBatch0003 ProofBatch0000 ProofBatch0039 ProofBatch0002 ProofBatch0025 ProofBatch0044 ProofBatch0007 ProofBatch0011 ProofBatch0013 ProofBatch0059 ProofBatch0065 ProofBatch0010 ProofBatch0037 ProofBatch0006 ProofBatch0029 ProofBatch0057 ProofBatch0056 ProofBatch0032 ProofBatch0024 ProofBatch0063 ProofBatch0021 ProofBatch0052 ProofBatch0023 ProofBatch0041 ProofBatch0058 ProofBatch0046 ProofBatch0073 ProofBatch0074 ProofBatch0035 ProofBatch0019 ProofBatch0018 ProofBatch0004 ProofBatch0072 ProofBatch0014 ProofBatch0049 ProofBatch0067 ProofBatch0064 ProofBatch0038 ProofBatch0034 ProofBatch0022 ProofBatch0036 ProofBatch0008 ProofBatch0045 ProofBatch0005 ProofBatch0060 ProofBatch0068 ProofBatch0042 ProofBatch0009 ProofBatch0020 ProofBatch0053 ProofBatch0001 ProofBatch0026 ProofBatch0030 ProofBatch0043 ProofBatch0069 ProofBatch0070 ProofBatch0062 ProofBatch0028 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0061 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qb0u.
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
Import Qcq Qa9 Qat QT QN Qha Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax3 QKz Qef Qkl Q2U.
Import QBC SiteTracker.
Import Permutation.
Import Qawz.
Import lemmas.
Import QiN QaQ.
Import Qfu Qpl.
Import Qb0o Qb0t Qbf Qfc.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true/\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
End Qb0u.
Module Qb0v.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qae Qab QLU QaE QnT.
Import ProtectedGlobal.
Import QKe.
Import QaT QaL.
Import QGH QHX Qaxq QaR Qa0 Qa9.
Import Parameters.
Import QaJ QcF QaT Qaxq.
Definition Yebs {F}(s:state 64 F)tx hp log outer rows n:=FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=YbQ/\ Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) /\Yzi s log(w2n n)outer rows/\ Ymi s log(w2n n)hp outer/\Y0b s tx log(w2n n)hp rows.
Theorem Yebt {F}(s:state 64 F)bs tx msg fence first owns hp spec r:Y7 s bs tx msg fence first owns ->Yn s hp ->List.In spec tx_rows ->Yan s tx(record_offset spec)(Yo r) ->Ybl s hp r ->Yau owns r.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H I Sl Ready.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeK9 s tx _ _ spec _ Tr I Sl)as(q&Q&Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ&Apart).
assert(q=r)by exact(Yba s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End Qb0v.
Module Qb0w.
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
Import QT QU QaE QiN Qx2 QQ QbX QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxu Qat QcU Qaf Qaxy Qaj QLK.
Import Qay0 Qay1 Qay2 QLU QaQ Qay5 Qcw QaS.
Lemma Yebu {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:let p:=if deleting then YOb else YH1 in mapped s ->88<=w2n log ->w2n log+YP<=dimword 64 ->n<=YbQ ->YCJ root s log ->reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yj t=Yj fin ->Yn z before ->w2n before<=w2n Yy ->Yn t after ->Ymi z log n before row ->Ymi t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:YeKV p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(YeKh root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:YaJ(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(Yie p z fin(w2n before)ret(YN _ _(proj1 M)_ _ Site)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)Floor Run)as(top&Ptr&Grow&_).
unfold Yn in Final;rewrite(f_equal(@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as<-.
intros i I Target;destruct(Keep i I Target)as(key&K&stop&A&B&L&R&Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem Yebv {F}(s t:state 64 F)hp top log n tab ret row:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaT s hp row ->aligned 3 hp ->Ymi s log(w2n n)hp row ->88<=w2n log ->YCJ(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ymi t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeKb _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)as(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys).
exact(Yebu false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem Yebw {F}(s t:state 64 F)hp top log n tab ret row:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaT s hp row ->aligned 3 hp ->Ymi s log(w2n n)hp row ->88<=w2n log ->YCJ(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/Ymi t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeKc _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)as[Same|(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys)];[left;exact Same|right].
exact(Yebu true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
End Qb0w.
Module Qb0x.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcU Qaa QaQ Qae Qks Qab QBA QLU QaE QnT.
Import QaZ ProtectedGlobal.
Import Qau.
Import QKe.
Import QaT.
Import QHX Qa9 Qay7 Qay2.
Import Parameters.
Import QBA Qb0v Qb0w Qb0s Qb0p Qaj.
Theorem Yebx {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->YnR s tx hp log buf outer rows ->Yebs s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Yx1 s tx(Yo outer)rows tab hp ->YCJ body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yn t top ->(forall a,YD tx 72 a ->memory t a=memory s a) ->exists c,(c=n \/w2n c=w2n n+1) /\Yebs t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C&Cap&Hist&Ptr&Keys&Inner)T K Good U Run Final Words.
destruct Dir as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yn in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(Yebi s t tx hp hp log outer rows(w2n n)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap(N.le_refl _)Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ).
{ destruct deleting;[destruct(Yebm s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C Run);tauto|exact(Yebl s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count&Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbQ with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:Yuc t log(w2n n+1)(Yx1 s tx(Yo outer)rows)).
{ destruct deleting.
- destruct(YeKm s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p&z&_&_&_&_&Done)];tauto.
- destruct(YeKl s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p&z&_&_&_&_&Done);exact Done. }
assert(Save:forall r,YaT s hp r ->Ymi s log(w2n n)hp r ->Ymi t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(Yebw s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(Yebv s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+intros i I;destruct(Tables i I)as(q&copied&old&W1&W2&W3&Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yl;rewrite Words;[exact Word|]. unfold YD;rewrite Yq by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct deleting.
-- destruct(YeKe s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(YeKd s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
*split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End Qb0x.
Module Qb0y.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qad QaQ Qae Qks Qab QN8 QBA QaE.
Import ProtectedGlobal.
Import Qau.
Import QaT.
Import Qa9.
Import Parameters.
Import QBA QiN QN8 Qb0r.
Theorem Yeby {F}(s t:state 64 F)tx hp next log buf outer rows n:YnR s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+YP<=w2n tx ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp next log ->YnR t tx next log buf outer rows/\forall a,YD tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_&_&_&_&_&_&_&_& (R&Ord&Rs&_) &_).
assert(Tx:forall a,YD tx 72 a ->memory t a=memory s a)by(intros a[L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(YeJb s t tx hp next log buf outer rows D TxEnd ltac:(unfold Yn;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Al Size ltac:(intros k[<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r&I&Seg)]]Cell;[exact(Tx a Cell)| |].
+pose proof(Yjz s hp outer b len R Seg);pose proof(Yebk s hp outer b len R Seg);unfold YD in Cell;apply Mem;[left;lia|lia].
+destruct(Rs r I)as(Rr&_&Or&_);pose proof(Yjz s hp r b len Rr Seg);pose proof(Yebk s hp r b len Rr Seg);unfold YD in Cell;apply Mem;[left;lia|lia].
Qed.
End Qb0y.
Module QVR.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qab Qbh Qpl QaE.
Import ProtectedGlobal.
Import Qau.
Import QaT.
Import Qa9.
Import Parameters.
Import QaJ QiN.
Lemma Yebz {F}(s t:state 64 F)hp next log r:Ybl s hp r ->Yau(fun b n=>b=log/\n=YP)r ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp next log ->Ybl t next r.
Proof.
intros(Base&W&Wide&Live)Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(Ymt s t hp next _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(YcE s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End).
pose proof(Apart log YP b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold YD in Cell;unfold YU in Gap;[left;lia|lia].
Qed.
End QVR.
Module Qb0z.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaQ Qac Qab QN8 QBA QaE Qaxk.
Import ProtectedGlobal.
Import QN9 Qau.
Import QaT.
Import QHX Qa9 Qay2.
Import Parameters.
Import QBA QaJ QiN QN8 QlH QN9 Qb0s Qb0v Qb0x Qb0y QVR QCK.
Theorem Yec0 {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YP<=w2n tx ->YnR s tx hp log buf outer rows ->Yebs s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Ya s(strlit "value")val ->Yx1 s tx(Yo outer)rows tab hp ->YeJw s tx hp log outer rows ->YCJ(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top c,w2n hp<=w2n top/\w2n c=w2n n+1/\YnR t tx top log buf outer rows/\Yebs t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r&Target&Ready&Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_&_&_&_&H&Fit&Log&Limit&_).
destruct(YEM _ s s t hp log(Yo r)addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K V(reached_root _ _)Run)as(en&fin&rv&next&old&At&Ev&Exit&Cl&Te&Ke&Ve&Al&Size&Room&G&Dom&Byte&Mem).
destruct(Yeby s en tx hp next log buf outer rows(old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir&Words).
assert(Re:Ybl en next r).
{ refine(Yebz s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:Yau(YeJa tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(YeJc en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia)Re Sep Me Te Ke Ve Ev)as(top&Grow&Done).
pose proof(YeJl fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_&_&_&_&Ht&_).
assert(Word:forall a,YD tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(YJv en fin next r addr val rv a Re(proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size)Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(YfV _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(Yebx false s t tx hp top log buf outer rows n(Yo r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c&Choice&Last).
destruct(Yebl s t hp log n(Yo r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit(proj1 Hist)T Run)as(N&Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as<-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbQ with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qb0z.
Module Qb10.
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
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae.
Import Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS QbO Qc2 Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QcM QaE Qa9 QMb Qr5 QLL.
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
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ QU QaJ QiN QaE Qbe QbX QlH QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QeR QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker Qac.
Import Qab QaD Qb3 Qc2 QbO.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QS1 QTA QTc QaQ QT9 QTH QTu QTn Qyg QaT QUe QDW QO7 Qve QUx QKe QHX QUy QjJ QCJ QRY Qb07 QBm QQy Qat Qau QeR Qbh QlH QiN Qs2 QaE Qwr QaJ QQ.
Local Opaque Yi guestAst evaluate.
  Theorem Yec1 {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydn s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(L++(old++fresh)++warm) /\Yo q<>Yo r/\YV q b len) ->YD b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YEM root start s t hp log(Yo r)key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YP)by(unfold owns,YS,Yai,YdP,YbE,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YV q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcE s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YV q c k ->YD c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YP c k Ol Sg)as Sp.
apply Jf;unfold YD,YU in*;lia. }
assert(Gen:Ydn en next owns G).
{ apply(YlZ s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]]; [apply Bnd;unfold owns,YS,Yai,YdP,YbE;left;left;left;split;reflexivity|apply Bnd;unfold owns,YS,Yai,YdP,YbE;left;right;split;reflexivity|apply Bnd;unfold owns,YS,Yai,YdP,YbE;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:Yau(fun c k=>c=b/\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,YS,Yai,YdP,YbE;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,YS,Yai,YdP,YbE;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,YS,Yai,YdP,YbE;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(YfV _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Ylk en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]];[apply Jf;unfold YD in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import QKe QHX Qyg.
Lemma Yec2 {F}(s:state 64 F)tx log address xs ys count: (forall ptr,YgF xs ptr ->YgF ys ptr) ->Yuc s log count(Yx1 s tx address xs) ->Yuc s log count(Yx1 s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab&k&v&W&K&V&Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
  End Qb10.
Module Q7U.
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
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ QaJ Qx2 QiN QaE Qbe QbX QjJ Qkm Qe0 QC5 Qaa Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QaD QQy QaJ QQ QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTn QaT QUe QDW QO7 Qve QUy QjJ QCJ QRY QnT QTH QSp QTu QUx QBm QUD QKe QHX QGH Qyg Qau Qx2 Qaa.
Local Opaque Yi guestAst evaluate.
  Theorem Yec3 {F}(e:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbQ ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YRD e tx floor log kbuf address prior(w2n rn) ->Yuc e log(w2n rn)(Yx1 e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YeXv e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->forall w,witer QnT.journal_guard journal_body e w ->YeXz e w tx floor log kbuf address prior rn/\YeXv w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(YeY0 e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx&Ox&Dx);split;[exact(YeXY x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(YeXr x y tx log E Ox)|exact(YeXu x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(YeY1 e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(YeY2 e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
  Theorem Yec4 {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbQ ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YRD e tx floor log kbuf address prior(w2n rn) ->Yuc e log(w2n rn)(Yx1 e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yak e bs pl rows n bo arr tx log builder msg fence first ->YvC e tx log ->Yv0 e bs pl rows n bo arr tx log builder msg fence first L -> (forall p,YgF prior p ->exists q,List.In q L/\Yo q=p) ->witer QnT.journal_guard journal_body e w ->Ysf w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(Yec3 e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After(conj Re(conj OH(YeYM e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,prior,(List.filter(fun r=>bool_decide(Yaw r=32))rws).
assert(Cc:w2n count<=YbQ)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(YzS log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yl w(YhU log i)off=Yl e(YhU log i)off).
{ intros off O;unfold Yl;apply Keep;right;unfold YD;rewrite Yq by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yl in*;rewrite Keep;[exact Gc|left;unfold YD;rewrite Yq by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
  End Q7U.
Module QTB.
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
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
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
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUy QjJ QCJ QRY QnT QUx QBm QUD Q7U.
Local Opaque Yi guestAst evaluate.
Lemma Yec5 {F}(u:state 64 F)args b ls rt:code u=Yi ->QJ.entry_call u(strlit "state_restore")args b ls rt ->b=Yh guestFn_state_restore.
Proof.
intros C(vs&_&Lk&_).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as<- _ _;reflexivity|discriminate Lk].
Qed.
    Import Qby.
  Theorem Yec6 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->memory y=memory x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysf y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0&pr0&L0&N0&C0&D0&T0&R&O0).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
apply(YeYY x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yn in*;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End QTB.
Module Q8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT Qgk.
Open Scope N_scope.
Import Parameters.
Import Qab QJ QbK Qdx.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
  Lemma Yec7 f args tag key h:tag=strlit "EvmErr" ->YcR root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->Yez root start P h ->Yez root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(same u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(same u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with|-P ?z=>exact(same u z eq_refl Before)end.
Qed.
End Handled.
End Q8b.
Module QPs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qrv Qac Qaq QN QT Qgu QQ5 Q8b QbK Qdx Qbf Qaj Qab QQ QJ.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p||ev_store p.
Definition Yec8(handler:prog 64->bool)(p:prog 64):bool:=match p with|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont") |panLang.Return _=>true|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&Yfm handler(YFY finish_allow)h|_=>base_leaf p end.
Definition return_value(dv:exp 64)(offset:N):bool:=match dv with|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty") |Const w=>(offset=?128) &&(w2n w=?0) |_=>false end.
Definition Yec9(p:prog 64):bool:=match p with|panLang.Store de dv=>match Ykr de with Some k=>return_value dv(w2n k)|None=>false end|_=>false end.
Definition YecA p:=base_leaf p||Yec9 p.
Example return_finish_checked:Yfm(Yec8 YecA)(YFY finish_allow)(Yh guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Yi guestAst evaluate.
Lemma YecB handler p:Yec8 handler p=true ->base_leaf p=true \/ (exists k e,p=Assign Global k e/\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args/\tag=strlit "EvmErr" /\f=strlit "create_finish" /\ Yfm handler(YFY finish_allow)h=true.
Proof.
intros L;destruct p;cbn[Yec8]in L;try(left;exact L).
- destruct v;[left;exact L|right;left;lazymatch goal with|-context[Assign Global ?k ?e]=>exists k,e end;split;[reflexivity|]].
apply orb_true_iff in L as[L|L];apply bool_decide_spec in L;[left|right];exact L.
- destruct o as[[[dst|] [[tag[key h]]|]]|];try(left;exact L).
apply andb_true_iff in L as(L&C);apply andb_true_iff in L as(T&Fc);apply bool_decide_spec in T,Fc.
right;right;right;exists tag,key,h,m,l;auto.
Qed.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis mapped_start:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->Yez root start P(Assign Global k e).
Hypothesis store:forall de dv,Yec9(panLang.Store de dv)=true ->Yez root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YJ site f args ->YcR root start P site f args.
Local Lemma YecC p:base_leaf p=true ->Yez root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdJ _(Yb3 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.
Local Lemma YecD p:YecA p=true ->Yez root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(YecC p H)|].
destruct p;cbn[Yec9]in H;try discriminate H;now apply store.
Qed.
Theorem YecE:Yez root start P(Yh guestFn_finish_child).
Proof.
refine(Yd4D root start P transfer(Yec8 YecA)_ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(YecB YecA p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(YecC p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply(Yec7 root start P framed);[reflexivity| |].
+apply calls;[reflexivity|cbn;split;reflexivity].
+exact(Yd4D root start P transfer YecA YecD finish_allow calls mapped_start h H).
Qed.
End Effects.
End QPs.
Module QSu.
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
Import Qby QQ ProtectedGlobal Qad.
Import QbK Qaq.
Import Qaj Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QoD Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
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
Import QN QQ SiteTracker QJ Qaq QiN QaE Qad Qbe QbX Qbf Qaj QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QQ QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QBm QTB Qdx Qbf QbK Qaj QcI Qby.
  Definition finish_names:=QPs.finish_names.
Definition finish_allow:=QPs.finish_allow.
Definition base_leaf:=QPs.base_leaf.
Definition ev_store:=QPs.ev_store.
Definition handler_leaf:=QPs.handler_leaf.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Yi guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma YecF(x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(Yec6 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->YJ site f args ->YcR root start P site f args.
  Hypothesis placed:forall de dv(s:state 64 F)dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n Yy ->misses_words y dst(flatten v).
  End FinishChild.
End QSu.
Module QKg.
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
Import Qf2 SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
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
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QnT QBm QTB Q7U QUD QSu Qf2.
Local Opaque Yi guestAst evaluate.
Example restore_quiet:YeU(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
  Import QcK Qdx Qbf.
Definition no_calls(_:funname):=false.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
  Import Qby.
    Import ProtectedGlobal.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
          End QKg.
Module Qb11.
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
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qjy.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition YecG {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\ aligned 3 stop/\w2n hp<=w2n stop/\w2n stop<=w2n Yy.
  Import Qwr.
    End Qb11.
Module Qb12.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qf2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QSu QBm Qf2 QcK Qdx Qbf QQ QaE Qby ProtectedGlobal Qwr.
Local Opaque Yi guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Example create_facts:YeU(strlit "alloc")=true/\YeU(strlit "memcpy")=true/\ FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
    End Create.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
          End Qb12.
Module Qb13.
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
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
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
Import QN SiteTracker QJ QiN QaE Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5 QwW QFl Qmz QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM.
Import QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY.
Import QZD QJ2 QS1 QiN FirstDirectRows Qb10 Qb12 QBm Qb07 QQy Qat QcK Qdx QaE Qwr.
Local Opaque Yi guestAst evaluate.
    Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    End Commit.
End Qb13.
Module Qb14.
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
Import Qby Qag ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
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
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker.
Import Qab Qat QQy QiN Qag QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Local Opaque Yi guestAst evaluate.
  Import Qb07 Qb06 QTo Qat.
  Import QRA QBm Qb13 Qb10.
Example jdel_bs_keeps:forallb(Qag.entry_ok(strlit "bs")YeY7)(functions guestAst) &&Qag.keeps_key(strlit "bs")YeY7(Yh guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
  End Qb14.
Module Qb15.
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
Import QT QN QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QaA QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qa0 QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QzE QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ QU QaJ QiN QaE Qad Qbe QbX QJr QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QeR QaQ Qwr Qqf QaA Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl Qa0 QaT Qas QaE.
Open Scope N_scope.
Import QaA Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QnT QjJ QCJ SiteTracker Qac.
Import Qab QeR QcF QQy QaJ QiN QQ QaB QRo QQ4 QLU.
Import Qa0 QDW Qve QO7 QaQ QPU.
Import QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QLK QwW QSM QJr Qb07 Qb06 QTo Qat QcU QRA QBm Qb13 Qb10 Qb14 QJ2 QT9.
Local Opaque Yi guestAst evaluate.
  Lemma YecH {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->exists f16 f24 f32 f48 f64,List.In f16 fresh/\List.In f24 fresh/\List.In f32 fresh/\List.In f48 fresh/\List.In f64 fresh/\ Yl s tx 16=Word(Yo f16) /\Yl s tx 24=Word(Yo f24) /\Yl s tx 32=Word(Yo f32) /\ Yl s tx 48=Word(Yo f48) /\Yl s tx 64=Word(Yo f64) /\ List.NoDup[Yo f16;Yo f24;Yo f32;Yo f48;Yo f64].
Proof.
intros Lay;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tl&_&_&ND&_).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YOZ _ _ ND)as(ND1&_);destruct(YOZ _ _ ND1)as(_&Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
  Lemma YecI {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:Yhe w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[16;24;32;48;64] ->Yl w tx off=Word(Yo r0) ->Ybl w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_).
destruct(YecH w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f24&f32&f48&f64&I16&I24&I32&I48&I64&S16&S24&S32&S48&S64&_).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]]; [rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];injection S as E;rewrite(Yba w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
  Theorem YecJ {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->YvC s tx log ->mapped s ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n nj<YbQ -> (exists top z fin,evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\ (forall outer,YaT s hp outer ->Ymi s log(w2n nj)hp outer ->Ymi z log(w2n nj+1)top outer) /\ Yy8 s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\ code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key) -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,w2n nj<YbQ ->Yy8 s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yak en bs pl rows n bo arr tx log builder msg fence first ->YvC en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz)QEq DelStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydo s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeVf s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YOb in Ev.
destruct(YaG(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeYA z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbP _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz;rewrite Tz,Kz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeYB in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in*.
assert(FrEn:Yj en=Yj(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YP<=w2n tx)by exact After.
assert(OHen:YvC en tx log).
{ refine(YeY6 s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yj en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeYC en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yy8 s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yn en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yj en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(YeXJ _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem YecK {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:mapped start ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YvC s tx log ->Yn s hp ->aligned 3 hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s -> (forall(en u:state 64 F)v,w2n nj<YbQ ->Yy8 s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yak en bs pl rows n bo arr tx log builder msg fence first ->YvC en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydo s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeYJ root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)as[Same|(top&z&fin&Site&Ev&Frame&Ncap&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(YecJ Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import QRA QBm Qb13 Qb10 Qb07 Qb06 QcU.
Lemma w2n_add_small(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
  End Qb15.
Module Qb16.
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
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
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
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QDW QO7 Qve QUx QUy QjJ QCJ QRY Qb07 Qb06 QQy Qau QcU Qwr Qb08 Qb15 QUe QZD QTo QBm Qat Qajr Qfu.
Local Opaque Yi guestAst evaluate.
  Definition YecL {F}(s:state 64 F)(tx:word 64):=forall hp,Yn s hp ->exists r,Yl s tx 24=Word(Yo r) /\YaT s hp r.
  Theorem marks_keep {F}(s t:state 64 F)tx hp stop:YecL s tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<dimword 64 -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall r b len a,Yl s tx 24=Word(Yo r) ->YaT s hp r ->YV r b len ->YD b len a ->memory t a=memory s a) ->YecL t tx.
Proof.
intros Mr H Pt Le D B Fit Ktx Kr hq Hq.
pose proof(Ydo t stop hq Pt Hq)as Eq;subst hq.
destruct(Mr hp H)as(r&S&Tr);exists r;split.
- unfold Yl in*;rewrite Ktx;[exact S|].
unfold YD;rewrite(w2n_add_small tx 24 ltac:(lia));lia.
- apply(Y0U t hp stop r);[|exact Le].
apply(Yfc s t hp r Tr D B);intros b len cell Sg C;exact(Kr r b len cell S Tr Sg C).
Qed.
      End Qb16.
Module Qko.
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
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau Qbm QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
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
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QaJ QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QeR QaQ Qwr Qqf Qbe QJk Qbm.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab QaD QcF.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QDW QO7 Qve QUx QUy QjJ QCJ QRY Qb07 Qb06 QQy Qau QeR QcU Qwr QaJ Qb08 Qb15 QUe QZD QTo QBm Qat Qajr Qfu Qb16.
Local Opaque Yi guestAst evaluate.
  Definition YjZ {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,Yn s hp ->exists r,Yl s base off=Word(Yo r) /\YaT s hp r.
Definition YecM {F}(s:state 64 F)(bs tx msg:word 64):=YjZ s bs 72/\YjZ s tx 24/\YjZ s msg 152/\YjZ s msg 160.
Lemma YecN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yl s bs 72=Word(Yo r0) ->Ybl s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_&_&Gr&_).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(Yl s bs 72=Word(Yo y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(Yba s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma YecO {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->Yl s msg off=Word(Yo r0) ->Ybl s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Wl&Gr&_).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(Yl s msg 152=Word(Yo y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(Yba s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(Yl s msg 160=Word(Yo y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(Yba s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
  Definition YecP(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma YecQ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(YecP bs tx msg) ->Yl s base off=Word(Yo r0) ->Ybl s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[YecP List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <- <-.
- exact(YecN s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(YecI s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(YecO s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(YecO s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.
  Theorem YecR {F}(s t:state 64 F)base off len hp stop:YjZ s base off ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 -> (forall a,YD base len a ->memory t a=memory s a) -> (forall r b l a,Yl s base off=Word(Yo r) ->YaT s hp r ->YV r b l ->YD b l a ->memory t a=memory s a) ->YjZ t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(Ydo t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r&S&Tr);exists r;split.
- unfold Yl in*;rewrite Kb;[exact S|].
unfold YD;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(Y0U t hp stop r);[|exact Le].
apply(Yfc s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
    End Qko.
Module Q5r.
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
Import Q9v Qcb QaD Qcx Qas Qqs QLa Qof QDF QBu QbU QbB QaH Qgi QcZ Qfv Qb9 Qai QaB Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5 Q6E Q96 Qazy.
Open Scope N_scope.
Import Qae Qazz QFb Qdr QaL Qaa Qby.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem YecS input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper tx log buf address fence first ak hpP,reached body sys Ybk wrapper/\reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\lower<=clock mid/\ Ya process(strlit "msg")msg/\YhR process msg te/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YNN process tx log address/\ Yan process msg 152 first/\Yan process msg 160 ak/\ YeB process first/\YeB process ak/\ Yn process hpP/\w2n msg+176<=w2n first/\w2n first+88<=w2n ak/\w2n ak+88<=w2n hpP.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeaH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd2J input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6h input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeZi wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YCs call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y92 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YEs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YRW wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y4C wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YhR process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
destruct(YcyA input ctxt s0 k call msg lower D Full U P Time Msg)as(tab&ak&stop&S152&S160&WBase&WLow&WGap&Old&New).
assert(Etab:tab=first).
{ destruct S152 as(_&C1);destruct First as(_&C2);rewrite C1 in C2;injection C2 as E0;exact E0. }
subst tab.
destruct Old as(ks&ns&ord&half&_&_&EmptyAa&_).
destruct New as(Hstop&_& (AkLo&AkHi) & (ks2&ns2&ord2&half2&_&_&EmptyAk&_)).
destruct Prefix as[Hb Ha _ Sp _ _ Dom _ Keep].
assert(Ep:packet=stop).
{ change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Hb.
unfold Yn in Hstop;rewrite Hb in Hstop;injection Hstop as E0;exact E0. }
subst stop.
assert(Cell:forall off,off+8<=176 ->Yl process msg off=Yl call msg off).
{ intros off Lo0;unfold Yl;rewrite Keep;[reflexivity|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(Root:forall t,w2n t+88<=w2n packet ->YeB call t ->YeB process t).
{ intros t Fit0 E0;unfold YeB,Yl in*;rewrite Keep;[exact E0|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
exists process,mid,frame,msg,te,wrapper,tx,log,buf,address,fence,first,ak,top.
split;[exact E|split;[exact Process|split;[exact Body|split;[|split;[exact Name|split;[exact Empty|split;[exact Pg|split;[exact W|split;[exact Preserved|]]]]]]]]].
- pose proof(YaP _ _ _ _ Process)as T0;rewrite R,Body in T0;cbn[snd]in T0.
rewrite system_tail_shape in Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(evaluate_clock _ _ _ _ Tail)as L0;change(clock last<=clock returned)in L0;lia.
- split;[exact FirstAtProcess|split;[split;[rewrite Dom;exact(proj1 S160)|unfold Yl in*;rewrite(Cell 160 ltac:(lia));exact(proj2 S160)]|]].
split;[exact(Root first ltac:(lia)EmptyAa)|split;[exact(Root ak ltac:(lia)EmptyAk)|]].
split;[exact Ha|split;[exact WLow|split;[exact WGap|lia]]].
Qed.
Import QfF QaD.
  Import SiteTracker QaO QaH Qib Qck Qij QaQ Qam QaB Qann Qaj QJ QY QcZ QbX QaK.
Example child_tail_shapes:YaA=Seq panLang.Skip(Seq preparation prepared) /\ prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq Yrm Ycj)) /\ FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
  Theorem YecT {F}(after t:state 64 F)ret rec:code after=Yi ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(YaA,after)=(Some(panSem.Return ret),t) -> (exists r u,evaluate(preparation,after)=(Some r,u)) \/exists t1 launch last,evaluate(preparation,after)=(None,t1) /\ reached YaA after Ycj launch/\evaluate(Ycj,launch)=(Some(panSem.Return ret),last) /\ (forall a,a<>(rec+n2w 24)%w ->memory launch a=memory t1 a) /\globals launch=globals t1/\memaddrs launch=memaddrs t1/\be launch=be t1.
Proof.
intros C Cur Run.
destruct child_tail_shapes as(Sh1&Sh2&Fsnap).
pose proof(eq_rect _(fun q=>reached YaA after q after)(reached_root YaA after)_ Sh1)as R0.
rewrite Sh1 in Run.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Run)as(a0&Skip0&Run1).
pose proof(reached_child _ _ _ _ _ _ R0(seq_right_run _ _ _ _ Skip0))as R1.
rewrite evaluate_eqn in Skip0;injection Skip0 as<-.
rewrite evaluate_eqn in Run1;cbn[evaluate_body]in Run1;rewrite fix_clock_evaluate in Run1.
destruct(evaluate(preparation,after))as[[r|]t1]eqn:Prep;[left;exists r,t1;reflexivity|right].
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Prep))as R2.
assert(Ct1:code t1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Prep)C).
assert(Cur1:FLOOKUP(globals t1)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(YMm after t1 C Prep _(or_intror eq_refl));exact Cur).
rewrite Sh2 in Run1;pose proof(eq_rect _(fun q=>reached YaA after q t1)R2 _ Sh2)as R2'.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Run1)as(a1&Skip1&Run2).
pose proof(reached_child _ _ _ _ _ _ R2'(seq_right_run _ _ _ _ Skip1))as R3.
rewrite evaluate_eqn in Skip1;injection Skip1 as<-.
destruct(YdrM _ _ _ _ _ t1 t ret Run2)as(b&ls&rt&v&mid&last&En&G&Edge&Tail&Et).
pose proof(reached_child _ _ _ _ _ _ R3(Ys6 _ _ _ _ Edge))as R4.
destruct En as(vs&Args&L&_).
pose proof(Yp1 _ _ _ _ t1 t ret vs b ls rt v mid Run2 Args L G)as Shp.
destruct(YfI v Shp)as(w0&Ev0).
unfold lookup_code in L;rewrite Ct1,Fsnap in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals(FEMPTY|++ [])(dec_clock t1))mid _ Ct1 G)as Dm.
destruct(evaluate_invariants _ _ _ _ G)as(Dd&_&Bb&_).
lazymatch type of Tail with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Gn1:globals n1=globals t1)by exact(f_equal snd Dm).
assert(Mn1:memory n1=memory t1)by exact(f_equal fst Dm).
pose proof(fun Hf=>YaG _ _ n1 last ret Hf Tail)as RS;destruct(RS eq_refl)as(launch&St&Rest).
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ St))as R5.
assert(Ea:eval n1(YfP(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdQ;rewrite Gn1;exact Cur1).
assert(Ew:eval n1(Var Local(strlit "snapshot"))=Some(ValWord w0)).
{ unfold n1;cbn[eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[rewrite Ev0;reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(YbT _ _ _ _ _ _ Ea Ew St)as(_&_&Keep).
destruct(Ybr _ _ _ _ St)as(_&Gs).
destruct(evaluate_invariants _ _ _ _ St)as(Ds&_&Bs&_).
exists t1,launch,last;split;[reflexivity|split;[exact R5|split;[exact Rest|split;[|split;[|split]]]]].
- intros a Na;rewrite(Keep a Na),Mn1;reflexivity.
- rewrite Gs;exact Gn1.
- rewrite Ds;exact Dd.
- rewrite Bs;exact Bb.
Qed.
  End Q5r.
Module Q6a.
Import Qkk QbE QcH QZ QeE.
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
Import QQ QaX Qad.
Import SourceSemantics.
Import QaT Qhl QhP QcF Qdw Qat Qau QaJ Qbi QaD Qa9 QdQ.
Local Opaque Yi guestAst evaluate.
  Definition YWq {F}(s t:state 64 F)(r:table_instance):=forall b len x,YV r b len ->YD b len x ->memory t x=memory s x.
Lemma YecU {F}(s:state 64 F)hp r:YaB s hp r ->YEc s(Yo r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_&_&_&Min&_&_&_&_&Shape).
assert(LH:exists pos next,YdN s tab ks ns ord pos size(8*lanes)(2*half) /\Ydd s tab(n2w 0)next(2*half)(8*lanes)).
{ destruct Shape as[(Lay&Head&_)|(pos&next& ((Lay&Head) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Head). }
destruct LH as(pos&next&Lay&Head).
destruct Lay as((HR&NR&OR) &KL&KN&P&W& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YEc,YQU;cbn[Yo];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yy)with 2952790016 in OR.
assert(Bounds:size<dimword 64/\8*lanes<dimword 64/\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma YecV {F}(s:state 64 F)hp h q r:YaB s hp q ->Ybl s h r ->Yo q=Yo r ->q=r.
Proof. intros A B E;rewrite<-(YecU s hp q A),<-(YrX s h r B);now rewrite E. Qed.
  Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\Yl s msg off=Word(Yo r).
    Lemma YecW(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small k)by lia;apply N.mod_small;exact H. Qed.
Lemma nodup_app_apart {A}(l1 l2:list A)a:List.NoDup(l1++l2) ->List.In a l1 ->List.In a l2 ->False.
Proof.
induction l1 as[|x l IH];cbn;[tauto|].
intros N I J;apply NoDup_cons_iff in N as[Nx Nl];destruct I as[<-|I];[apply Nx;apply in_or_app;right;exact J|exact(IH Nl I J)].
Qed.
Definition tracked {F}(s:state 64 F)msg r:=warm_member s msg r/\YEc s(Yo r)=r/\ w2n(Yo r)+88<=w2n(array_keys(table_arrays_at r)).
Lemma YecX {F}(s:state 64 F)msg hp owns L warm r:List.Forall2(YaU s msg)message_access_rows warm ->Yeq s hp owns L ->(forall q,List.In q warm ->List.In q L) ->tracked s msg r ->List.In r warm.
Proof.
intros Warm Group Sub((off&Off&Wslot) &Rd&_).
assert(Wm:exists q,List.In q warm/\Yo q=Yo r).
{ unfold message_access_rows in Warm.
inversion Warm as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
destruct Off as[->| ->].
- exists y0;split;[cbn;tauto|].
pose proof(proj2(proj1 R0))as S0;change(Yl s msg 152=Word(Yo y0))in S0;rewrite S0 in Wslot;injection Wslot as E0;exact E0.
- exists y1;split;[cbn;tauto|].
pose proof(proj2(proj1 R1))as S1;change(Yl s msg 160=Word(Yo y1))in S1;rewrite S1 in Wslot;injection Wslot as E0;exact E0. }
destruct Wm as(q&Iq&Eq).
pose proof(YecU s hp q(proj1(proj1 Group q(Sub q Iq))))as Rq.
rewrite Eq,Rd in Rq;rewrite Rq;exact Iq.
Qed.
Lemma YecY {F}(s t:state 64 F)msg r:tracked s msg r ->YWq s t r ->(forall off,off=152 \/off=160 ->Yl t msg off=Yl s msg off) ->tracked t msg r.
Proof.
intros((off&Off&W) &Rd&Lo)Kept Msg.
split;[exists off;split;[exact Off|rewrite(Msg off Off);exact W]|split;[|exact Lo]].
assert(Cell:forall o,o+8<=88 ->Yl t(Yo r)o=Yl s(Yo r)o).
{ intros o Ho;unfold Yl;apply(Kept(Yo r)88);[unfold YV,YIi,Yr5;left;split;reflexivity|].
pose proof(w2n_lt(array_keys(table_arrays_at r))).
unfold YD;rewrite YecW by lia;lia. }
rewrite<-Rd at 2;unfold YEc,YQU;rewrite !Cell by lia;reflexivity.
Qed.
  Theorem YecZ {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret r:YaV s bs tx msg fence first owns ->List.In row(owner_rows o) ->o<>warm_fields ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->tracked s msg r ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YWq s t r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member NotWarm Slot M T K V Fit Query Tr Run.
pose proof(YecX s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\List.In item(old++fresh) /\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |exfalso;exact(NotWarm eq_refl)].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;left;apply in_or_app;right;left;reflexivity|exact Binding]].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;right;apply in_or_app;right;left;reflexivity|exact Binding]]. }
destruct Sel as(pre&item&post&ListEq&Iitem& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Nw:Yo r<>Yo item).
{ intros E;rewrite map_app in Unique;apply(nodup_app_apart _ _(Yo r)Unique);[rewrite E;apply in_map;exact Iitem|apply in_map;exact Iw]. }
assert(IqG:List.In r(pre++item::post))by(rewrite<-ListEq;apply in_or_app;right;exact Iw).
rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
destruct(Ycy7 s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Ir:List.In r(pre++post)).
{ apply in_app_or in IqG as[I|[E0|I]];[apply in_or_app;left;exact I|exfalso;apply Nw;rewrite E0;reflexivity|apply in_or_app;right;exact I]. }
intros b len x Sg C;apply(Keep b len x);[right;exists r;exact(conj Ir Sg)|exact C].
Qed.
End Q6a.
Module Qb17.
Import Qas QbO QaD Qau QaU Qai.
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
Import QG Qak Qaj QQ QY QgW Qhy QaX Qae.
Import SourceSemantics.
Import Qac Qah Qbm QaT.
Import lemmas.
Import Qaw QZ Qax Qan Qdf QhI QaB QgP QbY Qab Qaz Qat Qcd QfS QbV Qa0 Qa9 QcH.
Import alignment.
Import QhW Qh9 Qc7 QmA.
Import QiP QhA Qbj Qbg Q7M Qbf Qeu QcZ QbX QQJ Qac6 Qba QR2 Qkt QW5 Qig QGZ QDS QO5 QBM QCh Q2i Qacd.
Import QcF Qat Qdw Qhl QeO Qrz QbV QbE Qio Qbe Q6a.
  Lemma Yeca {F}(s t:state 64 F)msg r:memory t=memory s ->tracked s msg r ->tracked t msg r.
Proof. intros E;unfold tracked,warm_member,YEc,YQU,Yl;rewrite E;exact(fun T=>T). Qed.
Lemma Yecb {F}(s:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r ->exists hp,Yn s hp/\YaB s hp r/\Yau owns r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Tr.
pose proof(YecX s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
exists hp;split;[exact H|exact(proj1 Group r(in_or_app _ _ _(or_intror Iw)))].
Qed.
Lemma Yecc {F}(s t:state 64 F)bs tx msg fence first owns r b0 len0:YaV s bs tx msg fence first owns ->tracked s msg r ->owns b0 len0 -> (forall a,w2n a+8<=w2n b0 \/w2n b0+len0<=w2n a ->memory t a=memory s a) ->YWq s t r.
Proof.
intros G Tr O Out;destruct(Yecb s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;apply Out;destruct(Ap b0 len0 b len O Sg)as[L|L];unfold YD in C;[right|left];lia.
Qed.
Lemma Yecd {F}(s t:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r ->owns(n2w 88)(w2n bs+80-88) -> (forall hp,Yn s hp ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->YWq s t r.
Proof.
intros G Tr O Low;destruct(Yecb s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydw s hp r b len Rd Sg)as(Lo&Hi).
pose proof(proj1 Rd)as Base;unfold sourceBase in Base.
unfold YD in C;apply(Low hp H);destruct(Ap _ _ b len O Sg)as[L|L];change(w2n(n2w 88:word 64))with 88 in L;lia.
Qed.
Lemma Yece {F}(s t:state 64 F)msg r:tracked s msg r ->YWq s t r ->w2n msg+176<=dimword 64 ->(forall a,YD msg 176 a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros Tr K Fit Msg;apply(YecY s t msg r Tr K);intros off Off;destruct Off as[->| ->];unfold Yl;apply Msg;unfold YD;rewrite YecW by lia;lia.
Qed.
Lemma Yecf {F}(s:state 64 F)bs tx msg fence first owns:YaV s bs tx msg fence first owns ->w2n msg+176<=dimword 64/\w2n tx+72<=w2n msg.
Proof. intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&_);pose proof(w2n_lt first);lia. Qed.
Lemma Yecg {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row key name r:mapped s ->YaV s bs tx msg fence first owns ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->tracked s msg r ->evaluate(Yep(record_offset row)name,s)=(None,t) ->YWq s t r.
Proof.
intros M G Member Key Fit Query Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(YecZ en fin bs tx msg fence first owns transaction_fields row(Yo item)key(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yech {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)addr ret r:mapped s ->YaV s bs tx msg fence first owns ->w2n addr+20<=dimword 64 -> (forall a,YcI addr 20 a ->exists b len,owns b len/\YD b len a) ->Ya s(strlit "addr")addr ->tracked s msg r ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YWq s t r.
Proof.
intros M G Fit Query Addr Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(YecZ en fin bs tx msg fence first owns block_fields row(Yo item)addr(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yeci {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:mapped s ->YaV s bs tx msg fence first owns ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->tracked s msg r ->evaluate(Yep 40 "k",s)=(None,t) ->YWq s t r.
Proof.
intros M G addr Fit Key Tr Run;set(row:=Build_record_table 40 52 56 8).
refine(Yecg s t bs tx msg fence first owns row addr "k" r M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Tr Run).
intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
Theorem Yecj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret r:let buf:=YE bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->tracked s msg r ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YWq s t r.
Proof.
intros buf M G Buf Lo Floor Tr Run.
pose proof(Yecf s bs tx msg fence first owns G)as(MsgFit&MsgAbove).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- intros b len x _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd4A s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(f_equal fst Before:memory en=memory s)as MemEn.
pose proof(Yeca s en msg r MemEn Tr)as Te.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Yd49 entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;assert(Kz:YWq entry z r)by(apply(Yecc entry z bs tx msg fence first owns r buf 64 Ge0 Te ltac:(apply Cover;left;apply active_key_region));intros a Hor;apply Around;destruct Hor;[left|right];lia);assert(Tz:tracked z msg r)by(apply(Yece entry z msg r Te Kz MsgFit);intros a C;apply Around;right;unfold YD in C;lia)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
assert(Tu:tracked u msg r)by exact Tz.
pose proof(Yeci u mid bs pl rows n bo arr tx log builder msg fence first owns Cover r Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Tu Write)as Km.
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem.
intros b0 len x Sg C;rewrite Mem,(Km b0 len x Sg C);change(memory z x=memory s x);rewrite(Kz b0 len x Sg C);exact(f_equal(fun m=>m x)MemEn).
Qed.
Lemma Yeck input ctxt s0 k sys en last lower bs tx msg fence first(owns:word 64->N->Prop)rv h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yn en h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory last x=memory en x.
Proof.
intros D start Sys Site U P G Floor Run Time Hh x L Hx;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yn in Hh,Hp;rewrite Hh in Hp;injection Hp as<-.
destruct(Ycvk input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last h nib x lower rv D At Hh Hi Hx Nib);try assumption;lia.
Qed.
Theorem Yecl input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->tracked en msg r ->YWq en last r.
Proof.
intros D start Sys Site U P G Floor Run Time Tr.
apply(Yecd en last bs tx msg fence first owns r G Tr);[apply Cover;left;left;unfold YbE;right;right;right;right;right;auto|].
intros h Hh;exact(Yeck input ctxt s0 k sys en last lower bs tx msg fence first owns rv h D Sys Site U P G Floor Run Time Hh).
Qed.
Lemma Yecm {F}(s t:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r -> (forall hp,Yn s hp ->forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YWq s t r.
Proof.
intros G Tr Low;destruct(Yecb s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydw s hp r b len Rd Sg)as(Lo&Hi).
unfold YD in C;apply(Low hp H);lia.
Qed.
Lemma Yecn {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)r:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->tracked s msg r ->YWq s t r ->(forall a,YJQ owns a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros G Reg Tr K W;apply(Yece s t msg r Tr K(proj1(Yecf s bs tx msg fence first owns G)));intros a C.
apply W;exact(proj1(message_external_region s bs tx msg fence first owns a G Reg(or_introl C))).
Qed.
Theorem Yeco input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->tracked st msg r ->YWq st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- intros b len x _ _;change(memory(Yj last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(Yech en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(Yd46 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(Yecn en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yj before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yecl input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yj last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yj before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yj en)x=memory st x);now rewrite Entry.
Qed.
Theorem Yecp input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->tracked ex msg r ->YWq ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yj mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yecg mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Yd44 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
pose proof(Yecn mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>YlO dispatch msg a \/YO1 start bs a).
assert(Obs:forall a,protected a ->YJQ owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YVH _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold YbE;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\(forall a,protected a ->memory result a=memory after a) /\YWq after result r).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|split;[intros a _;change(memory(Yj result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yj result)x=memory after x);now rewrite Hit]].
change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yj m)msg r);rewrite Fm;exact Ta).
pose proof(Yecg m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Yd44 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
pose proof(Yecn m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yeco input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(Yd7r input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|split].
+intros a O;change(memory(Yj result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yj m)a=memory after a);now rewrite Fm.
+intros b len x Sg C;change(memory(Yj result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yj m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr&Wr&K5).
assert(Tr5:tracked result msg r).
{ apply(Yece after result msg r Ta K5(proj1(Yecf _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(K6:YWq result lookup r).
{ apply(Yecm result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(Yece result lookup msg r Tr5 K6(proj1(Yecf _ _ _ _ _ _ _ Gr)));intros a C;unfold YD in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yecj lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yj ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yj mark)x=memory ex x);now rewrite Entry.
Qed.
End Qb17.
Module Q8c.
Import Base.
Import words alignment.
Import panSem.
Import QcH QHF QpN Qau Qat Qa9.
Open Scope N_scope.
Theorem Yecq hp row key lanes:aligned 3 key ->Yaw row<=8*lanes ->w2n key+8*lanes<=w2n hp ->Yau(fun b len=>b=key/\len=8*lanes)row ->let a:=table_arrays_at row in YpU(Yo row)hp(array_keys a)(array_nodes a)(array_order a) (Yde a)(table_stride row)key(Yaw row).
Proof.
intros Align Size Bound Apart.
assert(Width:w2n key+Yaw row<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply aligned_iff in Align;change(w2n key mod 8=0)in Align.
assert(Packet:forall a,YcI key(Yaw row)a ->w2n key<=w2n a/\w2n a+8<=w2n key+8*lanes).
{ intros a(j&J& ->);rewrite(YoW key(Yaw row)j Width J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate))as KeyDiv.
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate))as SumDiv.
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate))as Rest.
lia. }
assert(Away:forall b len a,YV row b len ->YcI key(Yaw row)a ->Yxq a b len).
{ intros b len a Seg Contains.
pose proof(Packet a Contains)as(Low&High).
pose proof(Apart key(8*lanes)b len(conj eq_refl eq_refl)Seg)as Sep.
unfold YU in Sep;unfold Yxq;lia. }
split.
- intros a WordAt;split;[pose proof(Packet a WordAt);lia|].
exact(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt).
- split;[lia|].
split.
+pose proof(Apart key(8*lanes) (array_keys(table_arrays_at row)) ((Yde(table_arrays_at row)+1)*table_stride row) (conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))as Sep.
unfold YU in Sep;lia.
+intros a WordAt.
exact(conj(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt) (conj(Away _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))WordAt) (conj(Away _ _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))WordAt) (Away _ _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))WordAt)))).
Qed.
End Q8c.
Module QRD.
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
Import lemmas.
Import QN QT Qae Qad QQ Qaj Qab QJ QZD Q8c Qs2 QcU Qat Qau Qr8 QaB Qjy QZ QU.
Local Opaque Yi guestAst evaluate.
Example warm_address_facts:Yh guestFn_warm_address=Seq(panLang.Call(Some(None,None))(strlit "htab_set") [panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]);Var Local(strlit "addr");Const(n2w 1)])(panLang.Return(Const(n2w 0))) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma Yecr {F}(x:state 64 F)g base off tab:FLOOKUP(globals x)g=Some(ValWord base) ->eval x(panLang.Load One(Op asm.Add[Var Global g;Const(n2w off)]))=Some(ValWord tab) ->Yl x base off=Word tab.
Proof.
intros G E;cbn[eval extra.OPT_MMAP lookup_kvar]in E;rewrite G in E;cbn in E.
destruct(classical_dec _);[|discriminate E];injection E as E;rewrite word_add_n2w,N.add_0_r in E;exact E.
Qed.
  Theorem Yecs {F}(s t:state 64 F)child r hp a ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")a ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop r',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo r'=Yo r/\Yaw r'=Yaw r/\table_stride r'=table_stride r/\YaT t stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)r ->YD base bytes cell ->memory t cell=memory s cell) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yo r).
{ pose proof(Yecr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaT e2 hp r)by exact(Yh6 s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(Yecq hp r a 3 Aa ltac:(lia)Ka Ap)as RQ;cbv zeta in RQ.
destruct(YeaO e2 z r hp a vw v Tr2 H2 Al Lim RQ Me2 Ht Hk Hv Body)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists stop,r';split;[unfold Yn;rewrite Gt;exact Pt|split;[exact At'|split;[exact Span|split;[exact Ea|split;[exact Eb|split;[exact Es|]]]]]].
split;[apply(Yh6 z t stop r');[exact Mt|rewrite Dmt,Dz;reflexivity|rewrite Bmt,Bz;reflexivity|exact Tr']|].
split;[exact ApT|split;[|split;[exact Dmt|exact Bmt]]].
intros base bytes cell B1 B2 B3 ApX C.
rewrite Mt.
exact(Ylk e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body base bytes cell B1 B2 B3(proj1(YfV _ _)ApX base bytes(conj eq_refl eq_refl))C).
Qed.
Example warm_address_lookup:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yect {F}(x y:state 64 F)(arg:exp 64)child r hp a:mapped x ->eval x arg=Some(ValWord a) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yl x child 168=Word(Yo r) ->YaT x hp r ->Yn x hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->exists stop r',Yn y stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo r'=Yo r/\Yaw r'=Yaw r/\table_stride r'=table_stride r/\YaT y stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)r ->YD base bytes cell ->memory y cell=memory x cell) /\ memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr H Al Lim Bytes Aa Ka Ap Call.
destruct(call_none _ _ x y Call)as(b&ls&rt&v&z&En&Body& ->).
destruct(YdG x(strlit "warm_address")_ b ls rt _ _ _ 0%nat(strlit "addr")arg(proj1 M)En warm_address_lookup eq_refl eq_refl)as(a' & -> &Ea' &Ha).
rewrite Ea in Ea';injection Ea' as<-.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yecs e z child r hp a v M Ev Slot Ha(Yh6 x e hp r eq_refl eq_refl eq_refl Tr)H Al Lim Bytes Aa Ka Ap Body)as(stop&r' &Pt&At&Span&E1&E2&E3&Tr' &ApT&Keep&Dm&Bm).
exists stop,r';split;[exact Pt|split;[exact At|split;[exact Span|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
split;[exact(Yh6 z(set_locals(locals x)z)stop r' eq_refl eq_refl eq_refl Tr')|].
split;[exact ApT|split;[exact Keep|split;[exact Dm|split;[exact Bm|reflexivity]]]].
Qed.
Import Qks QlN.
  Lemma Yecu {F}(s:state 64 F)h0 r a:YaT s h0 r ->w2n h0<=w2n a ->Yau(fun b len=>b=a/\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(Yjz s h0 r c k Tr Sg);unfold YU;lia. Qed.
  Theorem Yecv {F}(x y:state 64 F)(arg:exp 64)child r h0 h1:mapped x ->eval x arg=Some(ValWord h0) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yl x child 168=Word(Yo r) ->YaT x h0 r ->aligned 3 h0 ->Yn x h1 ->aligned 3 h1 ->w2n h0+24<=w2n h1 ->w2n h1<=w2n Yy ->Yaw r<=24 ->evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->exists stop r',Yn y stop/\aligned 3 stop/\w2n h1<=w2n stop<=w2n Yy/\ Yo r'=Yo r/\Yaw r'=Yaw r/\table_stride r'=table_stride r/\YaT y stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n h1) ->Yau X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n h1 ->Yau(fun c k=>c=base/\k=bytes)r ->YD base bytes cell ->memory y cell=memory x cell) /\ memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr A0 H A1 Fit Lim Bytes Call.
exact(Yect x y arg child r h1 h0 M Ea Ev Slot(YrR x h0 h1 r ltac:(lia)Tr)H A1 Lim Bytes A0 Fit(Yecu x h0 r h0 Tr(N.le_refl _))Call).
Qed.
  End QRD.
Module Qb18.
Import QaD Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT QaL.
Import lemmas.
Import QZ QhI QbY Qab Qbi Qat QfS Qa9 QcH Qau.
Import alignment.
Import Qdw Q0d Qhl Qap Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH QfF.
Import FrameIterationWork Qgk.
Import QUk QgM.
Import asm.
Import QbX QaZ Qr7 Qbe Q3n.
Import ffi.
Import QAw QeG Qww Qa7 Qa2 Qa3 QiB Qdx QHK QyN QZJ QaN5.
Import QcU Qfu QcF Q6a Qb17.
  Import Qavw.
Lemma Yecw {F}(s:state 64 F)h r msg off:(off=152 \/off=160) ->YaT s h r ->Yl s msg off=Word(Yo r) ->tracked s msg r.
Proof.
intros Off Tr W;split;[exists off;exact(conj Off W)|split;[exact(YrX s h r(proj1 Tr))|]].
destruct r as[tab size lanes[ks ns ord half]];destruct Tr as((_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&_)) &_).
cbn[Yo table_arrays_at array_keys];exact(proj1(proj2 Lay)).
Qed.
Lemma Yecx {F}(s:state 64 F)msg items rest aa ak:List.Forall2(YaU s msg)message_access_rows items ->List.NoDup(map Yo(rest++items)) ->Yl s msg 152=Word aa ->Yl s msg 160=Word ak ->ak<>aa.
Proof.
intros Rows ND A K;unfold message_access_rows in Rows.
inversion Rows as[|a x l xs R0 R1];subst;inversion R1 as[|b y m ys R2 R3];subst;inversion R3;subst.
pose proof(proj2(proj1 R0))as X;pose proof(proj2(proj1 R2))as Y.
change(Yl s msg 152=Word(Yo x))in X;change(Yl s msg 160=Word(Yo y))in Y.
rewrite X in A;rewrite Y in K;injection A as<-;injection K as<-.
rewrite map_app in ND;idtac.
assert(N:List.NoDup(map Yo[x;y])).
{ clear - ND;induction(map Yo rest);[exact ND|inversion ND;auto]. }
inversion N as[|v vs Apart _];subst;cbn in Apart;tauto.
Qed.
Theorem Yecy {F}(s t:state 64 F)child tab key bs tx msg fence first owns h r:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaT s h r ->Yl s msg 160=Word(Yo r) ->YaT t h r/\Yl t msg 160=Word(Yo r) /\YaV t bs tx msg fence first owns.
Proof.
intros M K Ev Frame AA G Bs Tx Reg Fit Query Run Tr AK.
destruct(YeEv s t child tab key bs tx msg fence first owns M K Ev Frame AA G Run)as(hp&old&fresh&warm&H&Block&Fresh&Warm&Gr&ND&Peer).
assert(Sub:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
pose proof(Yecw s h r msg 160(or_intror eq_refl)Tr AK)as Track.
pose proof(YecX s msg hp owns _ warm r Warm Gr Sub Track)as In.
pose proof(Yecx s msg warm(old++fresh)tab(Yo r)Warm ND AA AK)as Ne.
destruct(Yd75 s t child tab key bs tx msg fence first owns M K Ev Frame AA G Bs Tx Reg Fit Query Run)as(_&Gt&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yfc s t h r Tr Dom Byte(fun b len a=>Peer r b len a(Sub r In)Ne))|split;[|exact Gt]].
pose proof(Yecf s bs tx msg fence first owns G)as(Mf&_).
pose proof G as(h0&old0&fresh0&warm0&H0&A&Limit&BsF&TxF&Fence&Top&Further&_).
unfold Yl;rewrite(Keep fence(w2n first-w2n fence)_ Reg);[exact AK|].
unfold YD;rewrite Yq by lia;lia.
Qed.
End Qb18.
Module Q6g.
Import QaD QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU QaS ProtectedGlobal Qav.
Import Parameters.
Import QG QQ QY QgW Qhy QaX Qae Qad QbH.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan QhI Qcw QbY Qab Qat QfS QbV Qa9 QcH Qau.
Import alignment.
Import QbE Qce Qc7 Qba Qdw Qb3 Q0d QacP QF0 Qhl QacT Qig Qbr Qm6 QacU Q6W QacX QacZ Qaca Qch Qap Ql4 Q2D QMR Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH QfF.
Import FrameIterationWork Qgk.
Import QUk QgM.
Import asm.
Import QbX QOm Qq9 QkI QyU QaZ Qr7 Qbe Qbf QacQ.
Import ffi.
Import QAw QeG Qww Qa7 Qa2 Qa3 Qa4 Qcu QbK QiB Qdx Qdb QFM QHK QyN QZJ Qln QaN5 QacF.
Import Q77 Q2i Q7f QDF QoG QcU Qfu QlN Qks QbV Qe3 Qfd Qcw QaS Qb3 QRD Q6a Qb17.
  Import Qb18.
Section SelectedAccessTable.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
Lemma Yecz {F}(s:state 64 F)h r msg:YaT s h r ->Yl s msg selected=Word(Yo r) ->tracked s msg r.
Proof. exact(Yecw s h r msg selected selected_access). Qed.
Lemma YID {F} p q(s t:state 64 F):reached p s q t ->be t=be s.
Proof.
intros At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
Lemma Yed0(msg:word 64)off:w2n msg+176<=dimword 64 ->List.In off[104;112;120;168] ->(msg+n2w selected)%w<>(msg+n2w off)%w.
Proof.
intros Fit In E;apply(f_equal w2n)in E;assert(selected=152 \/selected=160)by exact selected_access;rewrite !YecW in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma Yed1 {F}(s t:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r ->owns fence(w2n first-w2n fence) -> (forall hp,Yn s hp ->forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YWq s t r.
Proof.
intros G Tr Reg Low;pose proof(Yecf s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
destruct(Yecb s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydw s hp r b len Rd Sg)as(Lo&Hi).
unfold YD in C;apply(Low hp H);[lia|].
intros off In E;apply(f_equal w2n)in E;rewrite YecW in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(Ap _ _ b len Reg Sg)as[L|L];destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma Yed2 {F}(s t:state 64 F)bs tx msg fence first owns hp:YaV s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->Yl t msg selected=Yl s msg selected.
Proof.
intros G H Obl;pose proof(Yecf s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
unfold Yl;apply Obl;[rewrite YecW by lia;lia|intros off In;exact(Yed0 msg off Fit In)].
Qed.
Theorem Yed3 {F}(en s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop)r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en YpI s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YpI,s)=(None,t) ->tracked s msg r ->YWq s t r/\Yl t msg selected=Yl s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M Ev Cells Fr Link At Reg G Run Tr;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 0)YpI Checks s t _(YN _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I). }
split;[apply(Yed1 s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yn in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(Yed2 s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Theorem Yed4 {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv r:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en Ygq s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->tracked s msg r ->YWq s t r/\Yl t msg selected=Yl s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Tr.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 6)Ygq Checks s t _(YN _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yez Ygq s(YnW a(memory s a))Ygq).
{ refine(YAr _ _ _(YyH a(memory s a))Y5b _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure u z o(YN _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I). }
split;[apply(Yed1 s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yn in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(Yed2 s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Lemma Yed5 {F}(u v:state 64 F)child fee:YH child ->mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd73 fee,u)=(None,v) ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) /\globals v=globals u.
Proof.
intros Fr Mu Eu Fee;destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&Gl&Keep);split;[|exact Gl].
intros a Low;pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yed6 {F}(copied last:state 64 F)child tab(key stop:word 64)bs tx msg fence first(owns:word 64->N->Prop)(h:word 64)r:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->owns key(w2n stop-w2n key) ->aligned 3 key ->w2n key+24<=w2n stop ->YaT copied h r ->Yl copied msg selected=Word(Yo r) ->w2n h<=w2n key ->(selected=152 ->Yaw r<=24) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ exists top r',YaT warmed top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl warmed msg selected=Word(Yo r) /\forall hp,Yn warmed hp ->w2n top<=w2n hp.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Room Ak Gap Tr W Hk Bytes Run.
set(before:=fun s:state 64 F=>YaT s h r/\Yl s msg selected=Word(Yo r) /\forall hp,Yn s hp ->w2n h<=w2n hp).
set(after:=fun s:state 64 F=>exists top r',YaT s top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl s msg selected=Word(Yo r) /\forall hp,Yn s hp ->w2n top<=w2n hp).
assert(Heap0:forall hp,Yn copied hp ->w2n h<=w2n hp).
{ intros hp Hp;pose proof G as(h1&o&f&w&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hp,H1;rewrite Hp in H1;injection H1 as<-;pose proof(Bounds _ _ Room);lia. }
refine(Yd7P copied last child tab key bs tx msg fence first owns before after M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ _ Run).
- intros s Mem Gl Dom Byte;split;[exact(Yfc copied s h r Tr Dom Byte(fun b len c _ _=>f_equal(fun m=>m c)Mem))|split].
+unfold Yl;rewrite Mem;exact W.
+intros hp Hp;apply Heap0;unfold Yn in*;rewrite<-Gl;exact Hp.
- intros s t fee Ms Es Gs Fee(Trs&Ws&Hs).
destruct(Yed5 s t child fee Fr Ms Es Fee)as(Low&Gl).
pose proof(evaluate_invariants _ _ _ _ Fee)as(Dom&_&Byte&_).
pose proof Gs as(h1&o&f&w&H1&_&L1&_&_&_&Top&First&_).
pose proof(Hs h1 H1)as Hh;change(w2n Yy)with scratchStart in L1.
split;[|split].
+apply(Yfc s t h r Trs Dom Byte);intros b len c Sg C;apply Low.
pose proof(Yjz s h r b len Trs Sg);unfold YD in C;lia.
+unfold Yl;rewrite Low;[exact Ws|].
pose proof(Yecf s bs tx msg fence first owns Gs)as(MF&_);rewrite YecW by lia;lia.
+intros hp Hp;apply Hs;unfold Yn in*;rewrite<-Gl;exact Hp.
- intros s t Ms Ks Es Ss Vs Gs Warm(Trs&Ws&Hs).
destruct selected_access as[Chosen|Chosen].
+unfold after;rewrite Chosen in*.
rewrite Vs in Ws;injection Ws as Et.
pose proof Gs as(h1&o&f&w&H1&A1&L1&BsFit&TxFit&Fence&Top&First&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds _ _ Room)as(_&_&KeyTop).
pose proof(YrR s h key r Hk Trs)as Trk.
assert(Ea:eval s(Var Local(strlit "daddr"))=Some(ValWord key))by exact Ks.
assert(S168:Yl s child 168=Word(Yo r))by(rewrite<-Et;exact(proj2 Ss)).
destruct(Yecv s t(Var Local(strlit "daddr"))child r key h1 Ms Ea Es S168 Trk Ak H1 A1 ltac:(lia)L1(Bytes eq_refl)Warm)as(top&r' &Pt&_&_&E1&E2&_&Tr' &_&Frame&_&_&_).
exists top,r';split;[exact Tr'|split;[exact E1|split;[exact E2|split]]].
*assert(Trk2:tracked s msg r)by(apply(Yecw s h r msg 152(or_introl eq_refl)Trs);rewrite<-Et;exact Vs).
destruct(Yecb s bs tx msg fence first owns r Gs Trk2)as(hp&_&_&Ap).
pose proof(Bounds _ _ Reg)as(Fb&Fl&Ft).
pose proof(Yecf s bs tx msg fence first owns Gs)as(MF&_).
unfold Yl;rewrite(Frame fence(w2n first-w2n fence)(msg+n2w 152)%w Fb Fl ltac:(lia)).
-- rewrite<-Et;exact Vs.
-- intros b n0 c k0(-> & ->)Sg;exact(Ap _ _ c k0 Reg Sg).
-- unfold YD;rewrite YecW by lia;lia.
*intros hp Hp;unfold Yn in Hp,Pt;rewrite Hp in Pt;injection Pt as ->;lia.
+unfold after;rewrite Chosen in*.
destruct(Yecy s t child tab key bs tx msg fence first owns h r Ms Ks Es Ss Vs Gs Bs Tx Reg Fit Query Warm Trs Ws)as(Tt&SlotT&Gt).
exists h,r;split;[exact Tt|split;[reflexivity|split;[reflexivity|split;[exact SlotT|]]]].
intros hp H;destruct Gt as(top&o&f&w&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
unfold Yn in H,Pt;rewrite H in Pt;injection Pt as<-;pose proof(Limits _ _ Room);lia.
- intros s(Trs&Ws&Hs);exists h,r;exact(conj Trs(conj eq_refl(conj eq_refl(conj Ws Hs)))).
Qed.
Lemma Yed7:check_marks[] (Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma Yed8:Yg8(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma YyN:excludes_site Ynb Yno(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Theorem Yed9 input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->tracked warmed msg r ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\ YaV post bs tx msg fence first owns/\YWq warmed post r/\Yl post msg selected=Yl warmed msg selected/\ (forall low,YaJ low(globals warmed) ->YaJ low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yecf warmed bs tx msg fence first owns G)as(MF&_).
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yecp input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call Tr)as Ks;destruct(Yd8D input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(Ge&Wd&_);assert(Floor':forall low,YaJ low(globals ex) ->YaJ low(globals ef))by(intros low L;exact(Yie _ ex ef low val(proj1 Mw)Yed7 Yed8 YyN L Call))end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yl;apply Wd;left;unfold YD;rewrite YecW by lia;lia.
Qed.
Theorem YedA input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH gate child msg ->evaluate(Yf1,gate)=(YdZ false rv,ended) ->YaT gate h r ->Yl gate msg selected=Word(Yo r) ->(forall hp,Yn gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yaw r<=24) ->exists top r',YaT ended top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl ended msg selected=Word(Yo r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaT u top r' ->Yo r'=Yo r ->Yaw r'=Yaw r ->Yl u msg selected=Word(Yo r) ->(forall hp,Yn u hp ->w2n top<=w2n hp) ->exists top r',YaT ended top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl ended msg selected=Word(Yo r) /\forall hp,Yn ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply(Yecz u top r' msg Tu);rewrite E1;exact Wu).
destruct(Yed4 start en u ended lower child bs tx msg fence first base rv r' M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks&W152&Hp&Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YI _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(Yfc u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yn in*;rewrite<-Hp;exact H. }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Finish gate h r(reached_trans _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey&Gcop&Around).
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg&o&f&w&Hgp&Alg&Lg&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as<-.
pose proof(Yecf gate bs tx msg fence first base G)as(MF&_).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YID _ _ _ _ Where)as Bc.
assert(Trc:YaT copied h r).
{ apply(Yfc gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(Yjz gate h r b len Trg Sg);unfold YD in C;lia. }
assert(Wc2:Yl copied msg selected=Word(Yo r)).
{ unfold Yl;rewrite Around;[exact Wg|left;rewrite YecW by lia;lia]. }
destruct(Yed6 copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&top&r1&Tr1&E1&E2&W1&H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply(Yecz warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(Yed9 input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)as(post&z&Stores&Done&Back&Gz&Kz&Wz&Hz&Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YI _ _ _ _ Done Mp)as Mz.
assert(Trp:YaT post top r1)by(apply(Yfc warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yl post msg selected=Word(Yo r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yn post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw&_&_&_&Hw&_&Lw&_).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' &Hp' &Lo&_).
intros hp Hh;unfold Yn in Hh;rewrite Hh in Hp';injection Hp' as<-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply(Yecz post top r1 msg Trp);rewrite E1;exact Wp).
destruct(Yed3 en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr&Wr&Hr&Br).
assert(Trz:YaT z top r1)by(apply(Yfc post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yl z msg selected=Word(Yo r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yn z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yn in*;rewrite<-Hr;exact Hh).
pose proof(Yd7a en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaV end_arm bs tx msg fence first base).
{ change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YC8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yj end_arm=Yj z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaT end_arm top r1).
{ apply(Yfc z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yl end_arm msg selected=Word(Yo r))by(change(Yl(Yj end_arm)msg selected=Word(Yo r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yn end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yn(Yj end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(reached_trans _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
  Theorem YedB input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->YaT en h r ->Yl en msg selected=Word(Yo r) ->Yn en h ->(selected=152 ->Yaw r<=24) ->exists top r',YaT ended top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl ended msg selected=Word(Yo r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&Hp0&_&Hlim&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yj ex=Yj en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaT ex h r).
{ apply(Yfc en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply(Yecz ex h r msg Trx);change(Yl(Yj ex)msg selected=Word(Yo r));rewrite SFx;exact W).
pose proof(Yecp input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Trf:YaT ef h r)by exact(Yfc ex ef h r Trx Dom Byte Ks).
assert(Hx:YaJ(w2n h)(globals ex)).
{ change(YaJ(w2n h)(globals(Yj ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yn in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as<-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(Yie _ ex ef(w2n h)val(proj1 Mx)Yed7 Yed8 YyN Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ destruct(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(SFg:Yj gate=Yj ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaT gate h r).
{ apply(Yfc ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yl gate msg selected=Word(Yo r)).
{ unfold Yl;rewrite Obs;[exact W|left;unfold YD;rewrite YecW by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yn gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yn(Yj gate)hq)in Hq;rewrite SFg in Hq;change(Yn ef hq)in Hq.
destruct Hf as(hq' &Hq' &Lo&_);unfold Yn in Hq;rewrite Hq in Hq';injection Hq' as<-;exact Lo. }
destruct(YedA input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)as(top&r' &Trz&E1&E2&Wz&Hz).
assert(SFe:Yj ended=Yj z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(Yfc z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yl(Yj ended)msg selected=Word(Yo r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yn(Yj ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTable.
End Q6g.
Module Q8C.
Import QDF Qby QaD QaH QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QG QQ QY QgW QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbE QbX QtT QBM Qc7 Qof QfF Qgk QyW Qdg Qbr Qacq Qm6 QBU Qch Qln Qba.
Import extra.
Import option.
Import Qao Qay QbM Qap QaQ Qas Qt5 Qdr.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Qb04 QyW QBU QgR Qch QcU Qfu Q6g.
  Lemma YedC {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yl s msg 152=Word tab ->YeB s tab ->exists hp q,Yn s hp/\YaT s hp q/\Yo q=tab/\Yaw q<=24.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
unfold message_access_rows in Warm.
destruct warm as[|y0 l0];[inversion Warm|].
inversion Warm as[|a0 b0 l1 l2 R0 W1];subst.
destruct R0 as((_&S0) &Size&_);change(Yl s msg 152=Word(Yo y0))in S0;rewrite S0 in Slot;injection Slot as E0.
assert(Iy:List.In y0((old++fresh)++y0::l0))by(apply in_or_app;right;left;reflexivity).
destruct(proj1(proj1 Group y0 Iy))as(Base&W&St&C).
exists hp,y0;split;[exact H|split;[split;[exact(conj Base(conj W(conj St(YL9 _ _ _ _ _ _ C))))|left;rewrite E0;exact Empty]|split;[exact E0|]]].
rewrite Size;cbn;lia.
Qed.
Lemma YedD {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yl s msg 160=Word tab ->YeB s tab ->exists hp q,Yn s hp/\YaT s hp q/\Yo q=tab.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
destruct(Ybv s msg message_access_rows warm(Build_record_table 160 52 56 4)Warm(or_intror(or_introl eq_refl)))as(pre&item&post&Formula& (Cell&Width&Stride)).
destruct Cell as(_&W);change(Yl s msg 160=Word(Yo item))in W;rewrite W in Slot;injection Slot as Eq.
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Formula;apply in_or_app;right;now left).
destruct(proj1(proj1 Group item Member))as(Base&Wide&St&C).
exists hp,item;split;[exact H|split;[split;[exact(conj Base(conj Wide(conj St(YL9 _ _ _ _ _ _ C))))|left;now rewrite Eq]|exact Eq]].
Qed.
Import QDS.
Theorem YedE selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->YaT s h r ->Yl s msg selected=Word(Yo r) ->Yn s h ->(selected=152 ->Yaw r<=24) ->evaluate(preparation,s)=(None,t1) ->Ydg t1 bs pl rows n bo arr tx log builder msg fence first/\ exists top r' hp,YaT t1 top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl t1 msg selected=Word(Yo r) /\Yn t1 hp/\w2n top<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YI _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1&_&Byte1&_).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
unfold Yn in Hs,H;rewrite Hs in H;injection H as<-.
destruct(Yaz YA preparation s)as(j&Wk).
destruct(YDx s t1 j(proj1 M)Prep Wk)as[(Same&_)|(depth&finish&value&i&Cde&Eq&PrepRun&_&End&_&Dd&Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(Yd3d s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);first[exact Al|lia|exact Dom1|exact Byte1|unfold Yn;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(Yfc s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yl;rewrite Mem;exact W|split;[unfold Yn;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(YeaN s)as PrepR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YID _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime.
destruct(evaluate(YaA,s))as[res eof]eqn:Whole in EndTime;cbn[snd]in EndTime.
pose proof(evaluate_clock _ _ _ _ Whole)as T.
assert(Ord:YgY dispatch(child+n2w 168)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaT dispatch h r).
{ apply(Yfc s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YID _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yl dispatch msg selected=Word(Yo r))by(unfold Yl;rewrite SFd;exact W).
assert(Hd:Yn dispatch h)by(unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(YedB selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)as(top&r' &Tre&E1&E2&We&He).
pose proof(Yd8F input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he&_&_&_&He' &Ale&Hie&_).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_&_&ByteE&_).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YID _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(YI _ _ _ _ Eval Me)as Mend.
split.
{ apply(Yd3d ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yn;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(Yfc ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yl;rewrite MemT,MF;exact We|]]].
assert(Ht:Yn t1 he)by(unfold Yn in*;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.
  End Q8C.
Module Q9w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import QazW Qch QbQ Qd8 QBw QZ QQ QaH Qck QT QN QaA QB7 Qaj Qab QJ QaB.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
  Theorem YedF {F}(x y:state 64 F)child rec:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yer child ->empty_word x -> (YkC x child \/exists m,Yl x child 112=Word m/\YdEE y x m) ->evaluate(start_call,x)=(None,y) ->YeZ2 x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
rewrite(proj1 Mx),YapY in L;injection L as<- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in*.
assert(Men:mapped en)by exact Mx.
assert(Same:Yx y=Yx z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m&Ptr&C)].
- exact(YeZ1 en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(YdEF y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm&Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byt&_).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(YeYy en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
      Lemma YedG {F}(launch t:state 64 F)ret:evaluate(Ycj,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(Yqq,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(YaG start_call Yqq launch t ret eq_refl Run). Qed.
End Q9w.
Module Q8P.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QU.
Import Parameters.
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QaH QJ QfF QbX.
Import alist.
Import QG.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QBz Qgk.
  Lemma YedH {F}(o:state 64 F)body ls rt:code o=Yi ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->body=Yf3/\exists msg,Ya o(strlit "msg")msg.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals o)(strlit "msg"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yf3,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- _ _|discriminate L].
split;[reflexivity|].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfI v(eq_sym Sh))as(w& ->);exists w;exact V.
Qed.
  End Q8P.
Module Q9H.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG Qaj QaW QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QcT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qaq QcT QaH QG Qaj.
Import asm.
Import QbX QU QaW.
Import Qd7 QaX QcT.
Local Opaque Yi guestAst.
  Theorem YedI {F} mark fn body arg sites(start en:state 64 F):YbSS mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Ygm _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbSO in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc7 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUT fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YJ]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfI v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|reflexivity]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
  End Q9H.
Module Qb19.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qac Qad Qae QaT Qa0 Qc4 QaL Qbj Qq9 Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU Qeg Qaf QY QkI Qd7 QaRU QyI Qc7 QaX Qxu Qai QBM QaYb QfM Qkd Qan QcN QNn Qah Qaw QT0 QaNy QaYO QaYd QaYe.
Import SourceSemantics.
Local Opaque guestAst.
Import Q6s QjP.
Theorem YedJ input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yml ready/\follows_route YIB Yml ready Yh5 wrapper/\Yj ready=Yj codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Yt6 st owner ct ce/\YTy st owner tab cur ct ce/\ (forall h,Yn fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\ forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\ (112<=w2n owner ->block_prefix_frame sys st owner) /\ (Yt6 fin owner ct ce ->Yt6 lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YG1 fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YG1 lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YTy fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YTy lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Ycu3 start wrapper(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
destruct(ProofBatch0049.QyI.YcbH start sys mid mark after target M B Root New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yj mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YN _ _(proj1 M)_ _ Root). }
destruct(Ycuf _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yn second hp)by(change(Yn(Yj second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YPO _ _ _ _ _ Path).
destruct(Ycuq start sys mid mark after second done_ target lower owner hp M B Root New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YCS done_ owner ct ce cr).
{ apply(YcbF second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold YlI;lia|cbv[cr record_offset];lia|change(Yan(Yj second)owner 8 src);rewrite Frame;exact Slot|change(YJV(Yj second)frontier src 20 24);rewrite Frame;exact Live|change(YCS(Yj second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcQa start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(Ycuj start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold Yn in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc4.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yn in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(Ycv5 input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yan second base 8 src)by(change(Yan(Yj second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YJV second h src 20 24).
{ change(YJV(Yj second)h src 20 24);rewrite Frame;change(YJV after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(Ycv6 second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YJV second frontier src 20 24)by(change(YJV(Yj second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcUL second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yn in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists sys,done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YDr _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Ydh second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yn fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result f)by(change(Yn(Yj result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yj fin) /\be lookup=be(Yj fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yj fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yn(Yj ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Yt6(Yj result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yn(Yj result)f);rewrite FinalFrame;exact Hf.
++change(YG1(Yj result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result floorp)by(change(Yn(Yj result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YTy result base src cur ct ce)by(change(YTy(Yj result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(Ycv2 result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
Theorem YedK input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yml ready/\follows_route YIB Yml ready Yh5 wrapper/\Yj ready=Yj codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Yt6 st owner ct ce/\YTy st owner tab cur ct ce/\ (forall limit,w2n limit<=w2n owner ->YcO sys limit ->YcO st limit) /\ (Yt6 fin owner ct ce ->Yt6 lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YG1 fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YG1 lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YTy fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YTy lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
destruct(YedJ input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&tab&ct&ce&cur&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&TargetSys&Target&Base&SysTime&Cr&Ar&FinFrame&Prefix&Rest).
exists sys,st,fin,rv,lookup,codefin,cv,ready,target,owner,tab,ct,ce,cur.
do 17(split;[assumption|]). split;[|exact Rest].
intros limit Cut' Prior;apply(sponge_prefix_frame sys st limit owner);try assumption.
apply Prefix;destruct Prior as(bs&bt&_&_&Low&Gap&Fit&_);assert(112<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qb19.
Module Qb1A.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qac Qad Qae Qcq QaT QaL Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qde Qc7 QaX Qag Qai Qkt Qah Qaf QaU.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import Qh9 QmA QaNu QcN Qrz QT0 QhW Qy0.
Theorem YedL input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcO st limit ->w2n limit<=w2n owner ->YTy st owner tab hp ct ce ->Yn st hp ->w2n hp<=w2n Yy ->YTy t owner tab hp ct ce.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit R Ptr Hi.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&block&B&Slot&Low&Gap&Fit&All).
assert(Empty:YBI st limit block 20 24 YBT)by(first[exact All|exact(proj1 All)]).
destruct(YqK block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- change(YTy(Yj t)owner tab hp ct ce);rewrite Eq;exact R.
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yan en bs 72 block)by(change(Yan(Yj en)bs 72 block);rewrite Fr;exact Slot).
assert(Te:YBI en limit block 20 24 YBT)by(change(YBI(Yj en)limit block 20 24 YBT);rewrite Fr;exact Empty).
destruct(YcU9 en fin limit bs block v Me Be Se Low Gap Fit Te Read)as(G&_).
assert(Re:YTy en owner tab hp ct ce)by(change(YTy(Yj en)owner tab hp ct ce);rewrite Fr;exact R).
destruct(YcQY en fin bs block limit 20 24 v Me Be Se Te Read)as(_&_&Keep).
assert(Rf:YTy fin owner tab hp ct ce)by(apply(Ycv2 en fin owner tab hp ct ce Re);[now rewrite G|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Read))))|intros;apply Keep;lia]).
assert(Rb:YTy before owner tab hp ct ce)by(change(YTy(Yj before)owner tab hp ct ce);rewrite Next;exact Rf).
assert(H:Yn before hp)by(change(Yn(Yj before)hp);rewrite Next;change(Yn fin hp);unfold Yn;rewrite G;change(Yn(Yj en)hp);rewrite Fr;exact Ptr).
assert(Bb:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj before))(strlit "bs")=Some(ValWord bs));rewrite Next;change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite G;exact Be).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaP _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Ycvk input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older);rewrite Bb in Bo;injection Bo as<-.
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
change(YTy(Yj t)owner tab hp ct ce);rewrite Eq;change(YTy last owner tab hp ct ce).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
apply(Ycv2 before last owner tab hp ct ce Rb);[|exact Dom|exact Byte|].
+exact(Yao _ _(proj1 message_transaction_pointer) (after_block_read,before)C eq_refl _ _ End).
+intros a Lo Room _;apply(YkW before last a rv C);[|exact End].
apply(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Visit H Hi Room Nib);try assumption;lia.
Qed.
End Qb1A.
Module Qb1B.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qac Qad Qae Qcq QaT QaL Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qde Qc7 QaX Qai Qkt QaS QfM QNn Qah QaU.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import Qaa QaZV Qh9 QmA QaNu QcN.
Theorem YedM input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcO st limit ->w2n limit<=w2n(owner:word 64) ->w2n owner+72<=w2n(ct:word 64) ->w2n(ce:word 64)<=w2n(hp:word 64) ->Yt6 st owner ct ce ->YaJ(w2n hp)(globals st) ->Yt6 t owner ct ce/\exists bs tab cur,Yn t cur/\w2n hp<=w2n cur<=w2n Yy/\YG1 t limit bs tab.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit Gap CodeEnd R(base&Ptr&Floor&Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&tab&B&Slot&Low&Before&Fit&All).
assert(Empty:YBI st limit tab 20 24 YBT)by(first[exact All|exact(proj1 All)]).
pose proof(proj1(proj2(proj2 R)))as CFit.
assert(L:YG1 st limit bs tab)by(exact(conj B(conj Slot(conj Low(conj Before(conj Fit(or_introl Empty))))))).
destruct(YqK block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- split;[change(Yt6(Yj t)owner ct ce);rewrite Eq;exact R|].
exists bs,tab,base;split;[change(Yn(Yj t)base);rewrite Eq;exact Ptr|split;[lia|change(YG1(Yj t)limit bs tab);rewrite Eq;exact L]].
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yan en bs 72 tab)by(change(Yan(Yj en)bs 72 tab);rewrite Fr;exact Slot).
assert(Te:YBI en limit tab 20 24 YBT)by(change(YBI(Yj en)limit tab 20 24 YBT);rewrite Fr;exact Empty).
destruct(YcU9 en fin limit bs tab v Me Be Se Low Before Fit Te Read)as(G&Lt).
assert(Re:Yt6 en owner ct ce)by(change(Yt6(Yj en)owner ct ce);rewrite Fr;exact R).
assert(O:YcST en owner ct).
{ exists bs,tab,limit;split;[exact Be|split;[exact Se|split;[exact Te|split;[rewrite Yq by(pose proof(w2n_lt ct);lia);lia|lia]]]]. }
pose proof(YcSU en fin owner ct ce v Me Re O Read)as Rf.
assert(Rb:Yt6 before owner ct ce)by(change(Yt6(Yj before)owner ct ce);rewrite Next;exact Rf).
assert(Lb:YG1 before limit bs tab)by(change(YG1(Yj before)limit bs tab);rewrite Next;exact Lt).
assert(H:Yn before base)by(change(Yn(Yj before)base);rewrite Next;change(Yn fin base);unfold Yn;rewrite G;change(Yn(Yj en)base);rewrite Fr;exact Ptr).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaP _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Ycvk input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older).
rewrite(proj1 Lb)in Bo;injection Bo as<-.
pose proof(Ycvn input ctxt s0 k before last base nib owner ct ce lower rv D Visit Rb H Hi ltac:(lia)ltac:(lia)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Prev Saved End ltac:(lia))as Rlast.
destruct(Ycxg input ctxt s0 k sys before last base limit bs tab lower rv D Root Sub H Hi ltac:(lia)Lb Prev Saved End ltac:(lia))as(h&Hp&Bounds&Final).
split;[change(Yt6(Yj t)owner ct ce);rewrite Eq;exact Rlast|exists bs,tab,h;split;[change(Yn(Yj t)h);rewrite Eq;exact Hp|split;[lia|change(YG1(Yj t)limit bs tab);rewrite Eq;exact Final]]].
Qed.
End Qb1B.
Module Qb1C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qau QgU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA QdQ.
Import lemmas.
Import panLang.
Import QgU.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QNn Qbe Qnb QaYg QaNx.
Lemma YedN {F}(s:state 64 F)tab ks ns ord pos size stride cap(hp:word 64) (owns:word 64->N->Prop):YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp -> (forall b len,owns b len ->w2n hp<=w2n b) ->Yxb owns tab stride ks ns ord cap.
Proof.
intros((_&Nend&_) &Gap&Kend&_)End Above b len Own;specialize(Above _ _ Own).
unfold YoY;repeat split;right;lia.
Qed.
Lemma YedO {F}(s:state 64 F)hp bs tab(owns:word 64->N->Prop):YG1 s hp bs tab ->(forall b n,owns b n ->w2n hp<=w2n b) ->YzY s hp bs tab owns.
Proof.
intros(B&S&Low&Gap&Fit&Shape)Above;split;[exact B|split;[exact S|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n Own;right;specialize(Above _ _ Own);lia.
- destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_)|(ks&ns&ord&half&pos&next&Ready&Props)].
+left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exact(YedN s _ _ _ _ _ _ _ _ hp owns Lay End Above).
+right;exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Props)].
destruct Props as(_&_&_&_&_&_&End);exact(YedN s _ _ _ _ _ _ _ _ hp owns(proj1(proj1 Ready))End Above).
Qed.
Theorem YedP {F}(s t:state 64 F)hp owner tab stop buf ret bs bt limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yt6 s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YG1 s limit bs bt ->w2n limit<=w2n buf ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YG1 t limit bs bt.
Proof.
intros M H Hi Row Low Gap Stop K End Layout Before Run.
set(owns:=fun b:word 64=>fun n:N=>w2n limit<=w2n b).
apply(YcUI t limit bs bt owns).
exact(YcvB s t hp owner tab stop buf ret bs bt owns limit M H Hi Row Low Gap Stop K End(YedO s limit bs bt owns Layout(fun b n A=>A))Before ltac:(unfold owns;lia)Run).
Qed.
End Qb1C.
Module QY4.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbw QgW Qhy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG QfM.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac QhI Qan Qbw QbY Qd5 Qd7 QNn QP8 QfM QkI QaYV QvW Qab Qb19 QT0 QaYh Qb1A Qb1B Qb1C QQJ.
Theorem YedQ input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 wrapper ->lower<=clock wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists sys ready,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yml ready/\follows_route YIB Yml ready Yh5 wrapper/\ ((exists bs bt buf owner addr ct ce limit next,Yn ready next/\w2n next<=w2n Yy/\w2n limit<=w2n next/\(w2n buf+64<=w2n owner/\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\ YG1 ready buf bs bt/\YTy ready owner addr limit ct ce/\(Yt6 ready owner ct ce \/YcbI ready owner ct ce)) \/exists first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\Ycu5 first sys).
Proof.
intros D start Site Cut U P.
destruct(YedK input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&addr&ct&ce&limit&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&Target&Base&SysTime&Cr&Ar&Prefix&Carry&Slice&AM).
exists sys,ready;split;[exact Root|split;[exact Ready|split;[exact Route|]]].
destruct(YcuW input ctxt s0 k sys lower D Root ltac:(lia)U P)as(first&buf&Visit&Key&Shape&Cases).
destruct Cases as[->|Past];[left|right;exists first;auto].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcuV start sys M(Yaa _ _ _ D)Root)as(key&base&H&Gap&Stable).
unfold Yn in H,Base;rewrite Base in H;injection H as<-.
pose proof(Stable _ _(reached_root _ _))as B;rewrite Key in B;injection B as<-.
pose proof(Prefix buf ltac:(lia)Shape)as St.
pose proof Ar as(_&_&O&T&CE&Limit&_).
pose proof(YedL input ctxt s0 k sys st fin target rv lower buf owner addr limit ct ce D Root At Target Run ltac:(lia)U P St ltac:(lia)Ar Ptr Hi)as Rf.
assert(Credit:YaJ(w2n limit)(globals st))by(exists limit;split;[exact Ptr|lia]).
destruct(YedM input ctxt s0 k sys st fin target rv lower buf owner ct ce limit D Root At Target Run ltac:(lia)U P St ltac:(lia)ltac:(lia)Limit Cr Credit)as(R&bs&bt&cur&Ph&Bounds&L).
destruct(AM cur Ph Bounds Rf)as(next&Pn&Room&A').
destruct(Slice cur buf bs bt Ph(proj2 Bounds)ltac:(lia)L)as(n&Other&_&Bl).
unfold Yn in Pn,Other;rewrite Pn in Other;injection Other as<-.
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Look)).
pose proof(Carry R)as Rl;pose proof(Stable _ _ Look)as Sk.
assert(Low:88<=w2n owner)by(destruct Shape as(b&x&_&_&Low&Gap' &Fit&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(YcvD lookup codefin next owner ct ce buf cv addr limit Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)A' Code)as Adone.
pose proof(YedP lookup codefin next owner ct ce buf cv bs bt buf Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Bl(N.le_refl _)Code)as Bdone.
destruct(Ycum lookup codefin next owner ct ce buf cv Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Code)as(Post&Cdone).
exists bs,bt,buf,owner,addr,ct,ce,limit,next;split;[change(Yn(Yj ready)next);rewrite Frame;exact Post|split;[lia|split;[lia|split;[exact(conj Gap(Stable _ _(reached_trans _ _ _ _ _ _ Ready(YdD _ _ _ _ _ Route))))|]]]].
change(YG1(Yj ready)buf bs bt/\YTy(Yj ready)owner addr limit ct ce/\(Yt6(Yj ready)owner ct ce \/YcbI(Yj ready)owner ct ce));rewrite Frame;auto.
Qed.
End QY4.
Module Q9x.
Import QDF QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbB.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaL.
Import lemmas.
Import QZ.
Import alignment.
Import Qof QfF Qgk.
Import extra.
Import option.
Import Qdr.
Import asm.
Import list.
Import alist.
Import Q6a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH.
Import asm.
Import QaX QZ QbB.
Import Parameters.
Import lemmas.
Import extra.
Import option.
Import SourceSemantics.
Import QaL.
Import alignment.
Import Qof QbB QDF Qdr QaL Q6a.
Local Opaque Yi guestAst.
  Definition YedR {F}(s:state 64 F)(msg bs te tab ak:word 64):=YhR s msg te/\Yan s msg 152 tab/\Yan s msg 160 ak/\ YeB s tab/\YeB s ak/\YgJ s msg bs.
Lemma YedS {F}(s t:state 64 F)msg bs te tab ak(h:word 64):YedR s msg bs te tab ak ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->w2n ak+88<=w2n h ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->YedR t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))L1 L2 L3 Dm Keep.
pose proof(w2n_lt h)as Hh.
assert(Cell:forall b off,w2n b+off+8<=w2n h ->Yl t b off=Yl s b off).
{ intros b off B;unfold Yl;apply Keep;rewrite YecW by lia;lia. }
split;[split;[exact Mf|split;[exact Gap|split;[rewrite Cell by lia;exact Mte|rewrite Cell by lia;exact Zte]]]|].
split;[split;[rewrite Dm;exact D1|rewrite Cell by lia;exact C1]|].
split;[split;[rewrite Dm;exact D2|rewrite Cell by lia;exact C2]|].
split;[unfold YeB in*;rewrite Cell by lia;exact E1|].
split;[unfold YeB in*;rewrite Cell by lia;exact E2|].
exists ptr;split;[exact Pl|split;[exact Ph|]].
split;[rewrite Cell by lia;exact R24|split;[rewrite Cell by lia;exact R32|split;[rewrite Cell by lia;exact R104|split;[rewrite Cell by lia;exact R136|]]]].
intros j J;rewrite Cell by lia;exact(Rz j J).
Qed.
Lemma YedT {F}(s t:state 64 F)msg bs te tab ak:YedR s msg bs te tab ak ->memory t=memory s ->memaddrs t=memaddrs s ->YedR t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))Mem Dm.
unfold YedR,YhR,Yan,YeB,YgJ,Yl in*;rewrite Mem,Dm.
repeat split;try assumption;exists ptr;repeat split;assumption.
Qed.
Lemma YedU {F} q(s t:state 64 F):follows_route[seq_first;conditional_no]Yd9 s q t ->t=s.
Proof.
intros(b&u&Db&Run&b2&u2&Db2&Run2&_& ->).
rewrite(proj2 Ysu)in Db;cbn[descend]in Db;injection Db as<-.
rewrite(proj2 Ysu)in Run;inversion Run;subst.
inversion Run2;subst;reflexivity.
Qed.
  End Q9x.
Module Qb1D.
Import Qby Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QbO QbX.
Definition YedV {F}(s:state 64 F)bo:=exists bs pl rows n arr,sourceBase<=w2n bs/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YHZ s bs pl rows n bo arr/\ w2n YG<=w2n bs/\w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n bo.
End Qb1D.
Module Qb1E.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qb8 Qd5 QdK Qab Qgg Qat Qcd QfS QbO Qb1D.
Theorem YedW input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bo,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\ FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\YedV first bo/\ (first=sys \/Y09 Yk2 b Yof first sys).
Proof.
intros D start Sys Cut U P.
destruct(Ycxw input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ym5 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ycy5 b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&Bs&_&_&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct J as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&Fields&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
exists b,first,bo;split;[exact Visit|split;[exact At|split;[exact(proj1 Fields)|split;[|exact Which]]]].
exists bs,pl,rows,n,arr;split;[lia|split;[exact B|split;[exact Prepared|split;[exact Floor|split;[exact(proj1(proj2 Group))|lia]]]]].
Qed.
End Qb1E.
Module QKL.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import Qav QaH QG.
Import asm.
Import QbX QiB QaM Qd7 QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Import asm.
Import QbX QiB QaM QbN Qav Qdy Qd7 QaX Qbs.
  Fixpoint psize(p:prog 64):nat:=match p with|Seq a b|If _ a b=>S(psize a+psize b) |Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a) |_=>1 end.
Definition Yo0 f(b:prog 64):bool:=match FLOOKUP Yi f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],_=>true|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b|conditional_yes::r,If _ a _=>route_distinct r a|conditional_no::r,If _ _ b=>route_distinct r b|declaration_tail::r,Dec _ _ _ b=>route_distinct r b|binding_tail::r,DecCall _ _ f _ b=>Yo0 f b&&route_distinct r b|_,_=>false end.
Lemma YedX {F}(s:state 64 F)f args b1 ls1 rt1 b2 ls2 rt2:QJ.entry_call s f args b1 ls1 rt1 ->QJ.entry_call s f args b2 ls2 rt2 ->b1=b2/\ls1=ls2/\rt1=rt2.
Proof. intros(v1&A1&L1&_)(v2&A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma YedY {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Yo0 f b=false.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold Yo0.
destruct(FLOOKUP Yi f)as[[ps[body r]]|];[|discriminate L].
destruct(_&&_)%bool;[injection L as ->_ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma YedZ {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma Yeda {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma Yedb {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as<-;reflexivity.
Qed.
Lemma Yedc {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma Yedd {F} k sh f args q(s u1 u2:state 64 F):code s=Yi ->Yo0 f q=true ->child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(YedY _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1&l1&r1&v1&z1&E1&V1& ->).
destruct(L _ R2)as(b2&l2&r2&v2&z2&E2&V2& ->).
destruct(YedX _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- &_).
rewrite V1 in V2;injection V2 as<- <-;reflexivity.
Qed.
Strategy opaque[Yo0].
Theorem Yede {F} ds:forall p(s t1 t2:state 64 F)q,code s=Yi ->route_distinct ds p=true ->follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_& <-);destruct F2 as(_& <-);reflexivity|].
destruct F1 as(b1&u1&D1&R1&T1);destruct F2 as(b2&u2&D2&R2&T2).
rewrite D1 in D2;injection D2 as<-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as<-;cbn[route_distinct]in Dst;try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(YedZ _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfE _ _ _ _ C R2)Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(Yeda _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfE _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yedc _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfE _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yedc _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfE _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yedb _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfE _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yedd _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfE _ _ _ _ C R2)Dst T1 T2).
Qed.
  Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaD YPe sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],DecCall _ _ f _ q=>YPe p&&sys_allowed f&&excludes_site YPe sys_allowed q|seq_first::r,Seq a b=>negb(YPe p) &&excludes_site YPe sys_allowed b&&rel_check r a|seq_second::r,Seq a b=>negb(YPe p) &&excludes_site YPe sys_allowed a&&rel_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YPe p) &&rel_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YPe p) &&sys_allowed f&&rel_check r b|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YPe q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya3 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(YfE _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaR _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaR _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(YfE _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaR _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaR _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route YPe(Yh guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\ route_distinct sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\YPe Yh5=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yedf {F}(sys w1 w2:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 w1 ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk&Dst&Mk).
exact(Yede _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End QKL.
Module QNI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbN QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbX Qq9 QkI QtT QtV Qd7.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import QbX QU Qd7 QaX QbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbN QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbX Qq9 QkI QtT QtV.
Import extra.
Import asm.
Import Qd7 QkI Qc4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbN QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbX Qq9 QkI QtT QtV Qd7.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbN QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import extra.
Import asm.
Import Qq9.
Import alist.
Import QKL.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Lemma Yedg {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma Yedh {F} k sh f args q(s u:state 64 F):code s=Yi ->Yo0 f q=true ->child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh/\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(YedY _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::YIB.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yedi {F}(sys sc:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 sc ->exists mid ls rt ev ef,evaluate(Qc4.fresh_tx_call,sys)=(None,mid) /\ QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt/\ evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Y80 mid/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yml(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\ follows_route YIB Yml(set_var(strlit "code")ev(set_locals(locals mid)ef))Yh5 sc.
Proof.
intros C R;destruct sys_route_checked as(Chk&Dst&Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(Yh guestFn_process_unchecked_system_transaction)with(Seq Qc4.fresh_tx_call Y80)in Route,Dst,R|-*.
destruct Route as(b1&u1&D1&R1&b2&u2&D2&R2&Rest).
cbn[descend]in D1;injection D1 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[D0 Dst];apply negb_true_iff in D0.
pose proof(Yedg _ _ _ _ D0 R1)as Fresh.
change Y80 with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yml)in D2,R2,Dst.
cbn[descend]in D2;injection D2 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[Db _].
pose proof(YfE _ _ _ _ C R1)as Cm.
destruct(Yedh _ _ _ _ _ _ _ Cm Db R2)as(body&ls&rt&ev&ef&Ent&Run&_& ->).
assert(Eb:body=Yh guestFn_ext_code_of).
{ destruct Ent as(vs&_&L&_);unfold lookup_code in L;rewrite Cm in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst body.
pose proof(reached_child _ _ _ _ _ _(reached_root _ sys)R1)as Rmid.
exists u1,ls,rt,ev,ef;split;[exact Fresh|split;[exact Ent|split;[exact Run|split;[exact Rmid|split;[|exact Rest]]]]].
exact(reached_child _ _ _ _ _ _ Rmid R2).
Qed.
Lemma Yedj {F}(x:state 64 F)ls rt:code x=Yi ->QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->exists target,Ya x(strlit "target")target/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals x)(strlit "target"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as Els _;subst ls|discriminate L].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfI v(eq_sym Sh))as(w& ->);exists w;split;[exact V|].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
    End QNI.
Module Qb1F.
Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  End Qb1F.
Module Qb1G.
Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qby Qa9.
Import alignment.
Import QbX.
Import QKL QNI Qb1F.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  End Qb1G.
Module Q9d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG Qaj.
Import asm.
Import QU QgE QbW Qaf.
Import Parameters.
Import QaW QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import extra.
Import option.
Import list.
Import QcT.
Import Qgk.
Import Qpm Qd7 Q5r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem Yedk {F}(start x:state 64 F)msg:code start=Yi ->reached QG.entry_call start root_open x ->Ya x(strlit "msg")msg ->exists en,reached QG.entry_call start Ycq en/\Ya en(strlit "msg")msg/\Yx x=Yx en/\reached Ycq en root_open x.
Proof.
intros C Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(YkM _ _ _ _ _ A C Site eq_refl)as(s1&At1&E1).
destruct(YkM _ _ _ _ _ B C At1 eq_refl)as(s2&At2&E2).
destruct(YkM _ _ _ _ _ D C At2 eq_refl)as(s3&At3&E3).
destruct(YkM _ _ _ _ _ G C At3 eq_refl)as(en&At&E).
assert(Path:reached Ycq en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbR1 YbQz)en YbQz s3)in E.
inversion E;subst;match goal with R:evaluate(YbR1,_)=(None,_) |- _=>apply YbR5 in R;subst end.
unfold YbQz in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQy in E2;inversion E2;subst;unfold YbQx in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem Yedl {F} mark fn body arg sites(start en:state 64 F):YbSS mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s/\reached p s body en.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Ygm _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbSO in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc7 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUT fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YJ]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfI v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Q9d.
Module Qb1H.
Import Qby QaD.
Import QaH.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT Qei.
Import lemmas.
Import Qab.
Import Qbi Qat Qa0.
Import alignment.
Import Qc2 QbO Qcx.
Import Qq9 QfF Qgk.
Import extra.
Import option.
Import Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qc4.
Import QjP.
Import QJi QKC.
Import QKL QNI.
Import Qas.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT Qei.
Import lemmas.
Import Qab Qbi Qat Qa0 QbO Qc2 QjP.
Import alignment.
Import QJi.
Import Qc4 QKC Qas QbO Qcx QKL QNI.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Definition Yedm {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=exists hp items,Yn s hp/\List.Forall2(YaU s bs)(block_rows++[YaL])items/\ Yeq s hp(YbE bs pl rows n log bo arr region hp)items/\List.NoDup(map Yo items) /\ forall b len,YbE bs pl rows n log bo arr region hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem Yedn {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->Yedm s bs pl rows n bo arr log region ->exists hp stop old fresh,Yn s hp/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ List.Forall2(YaU t bs)(block_rows++[YaL])old/\List.Forall2(YaU t hp)tx_rows fresh/\ List.NoDup(map Yo(old++fresh)) /\Yeq t stop(YdP(YbE bs pl rows n log bo arr region hp)hp)(old++fresh) /\ w2n bs+80<=w2n hp/\w2n hp+72<=w2n stop/\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ forall b len,YdP(YbE bs pl rows n log bo arr region hp)hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp&old&H&Bind&Group&Unique&Bounds).
destruct(Ys3 start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T& (Bg&Dom&Byte&Cells)).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPJ start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YcmC t hp stop tx_rows(Yac hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
exists hp,stop,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(YcyC s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(Ycy2 s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+apply(Ycy6 s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
Theorem Yedo {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yedm s bs pl rows n bo arr log region ->exists tx,Ya6 t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(Yedn start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)as(tx&hp&old&fresh&_&Ts&Hp&Al&Hi&Block&Tx&Unique&Group&Bfit&Tfit&G&Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
  End Qb1H.
Module Qb1I.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QbY Qab Qh5 Qas QaM QET.
Import extra.
Import QvP QFu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Prefix.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>YlW bo arr pl rows n bs cells s).
End Prefix.
End Qb1I.
Module QkC.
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
Import QJ QY QaM.
Lemma cut_path_reaches {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End QkC.
Module Qb1J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QbY Qab Qnx Qh5 Qas QaM Qa5 QET.
Import extra.
Import Qaj QbK QvP QFu Qby QaH.
Import Qdc ProtectedGlobal.
Import QaX Qaq QaT.
Import lemmas.
Import QhI Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qo0 Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qb1G.
Import Qb1H.
Import Quj QPP QQh Qow QCu Qcs QF7 QtL Qkz QVW.
Import Qa3 FrameIterationWork.
Import QaYw.
Import Qb1I QFu Qbf Qdx QE8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yedp:=map strlit["tx_chain_id";"validate_transaction";"calculate_total_blob_gas";"fee_mul";"min";"u256_sub";"tx_has_access_list";"tx_is_blob";"tx_is_setcode"].
Definition Yedq f:=existsb(fun k=>bool_decide(f=k))Yedp.
Example prefix_readers_checked:forallb(arithmetic_reader 8)Yedp=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yedr {F}:@read_env F Yedq.
Proof.
intros f R;apply(Yb3 8);unfold Yedq in R;apply existsb_exists in R as(k&In&E).
apply bool_decide_spec in E;subst k;pose proof prefix_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition prefix_writers:=map strlit["encode_transaction";"alloc";"recover_sender_with_chain_id";"check_transaction";"get_account";
"calculate_blob_gas_price";"increment_nonce";"set_account_balance";"te_new";"msg_new";"htab_new";"keccak256";"htab_set";"memcpy";"compute_contract_address"].
Definition Yeds f:=existsb(fun k=>bool_decide(f=k))prefix_writers.
Definition Yedt(p:prog 64):=match p with panLang.Store _ _|panLang.StoreByte _ _|Assign Global _ _=>true|_=>false end.
Definition prefix_leaf p:=arithmetic_read_only Yedq p||Yedt p.
Definition prefix_callee f:=Yedq f||Yeds f.
Fixpoint spine_pieces(mark:prog 64->bool)(p:prog 64):list(prog 64+prog 64):=if mark p then[]else match p with|Seq a b=>inl a::spine_pieces mark b|Dec _ _ _ b=>spine_pieces mark b|DecCall _ _ _ _ q=>inr p::spine_pieces mark q|_=>[]end.
Definition Yedu leaf callee(x:prog 64+prog 64):=match x with|inl a=>Yfm leaf callee a|inr(DecCall _ _ f _ _)=>callee f|inr _=>true end.
Definition Yedv leaf(x:prog 64+prog 64):=match x with inl a=>invariant_sites leaf a|inr q=>[q]end.
Definition Yedw leaf mark p:=flat_map(Yedv leaf)(spine_pieces mark p).
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool)(mark:prog 64->bool).
Theorem Yedx p:forallb(Yedu leaf callee)(spine_pieces mark p)=true -> (forall q,List.In q(Yedw leaf mark p) ->leaf q=true ->Yez root start P q) -> (forall q f args,List.In q(Yedw leaf mark p) ->callee f=true ->YJ q f args ->YcR root start P q f args) ->spine_ok root start P mark p.
Proof.
induction p;intros Ck L C;unfold Yedw in L,C;cbn[spine_ok spine_pieces]in Ck,L,C|-*;destruct(mark _)eqn:Mk;try exact I;cbn[forallb flat_map Yedu Yedv]in Ck,L,C|-*;try exact I.
- exact(IHp Ck L C).
- apply andb_true_iff in Ck as(A&B);split.
+apply(YbQT root start P same leaf callee p1 A);intros;[eapply L|eapply C];try eassumption;apply in_or_app;left;assumption.
+apply IHp2;[exact B|intros;eapply L;[apply in_or_app;right;eassumption|assumption]|intros;eapply C;[apply in_or_app;right;eassumption|assumption|assumption]].
- apply andb_true_iff in Ck as(A&B);split.
+apply C with(f:=m0);[left;reflexivity|exact A|split;reflexivity].
+apply IHp;[exact B|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Sound.
Section Ordinary.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>YlW bo arr pl rows n bs cells s).
Definition Yedy(s:state 64 F):=inv s/\mapped s/\be s=be start.
  Definition Yedz(s:state 64 F):=exists t,Yx t=Yx s/\Yedy t.
Local Abbreviation sites:=(Yedw prefix_leaf Yol(Ydv false)).
  End Ordinary.
End Qb1J.
Module Qb1K.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QQ QbY Qcb QoV QZ Qae Qad Qav Qab Qnx Qh5 Qas QaM Qa5 QET.
Import extra.
Import QaV QvP QFu Qby QaH.
Import Qag Qdc QaS ProtectedGlobal.
Import QaX QaT.
Import lemmas.
Import QhI QcM Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QAU QUk QgV.
Import ffi.
Import QaRX Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qb1G.
Import Qb1H Qdx Quj QPP QQh Qow QCu Qcs QF7 QtL Qkz QVW.
Import Qa3 FrameIterationWork.
Import QAU QJa Qc6 Qbq QaS.
Import Qb1J QFu QaYF Qago Qav QcM QoV Qcb Qag ProtectedGlobal.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma Yee0 {F}(s:state 64 F)bo arr pl rows n bs cell idx:YbR s bo arr pl rows n bs cell ->Yl s bo 64=panSem.Word idx ->YLu s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(Ycxt _ _ _ _ J).
Qed.
Lemma Yee1 {F}(s:state 64 F)bo arr idx:YLu s bo arr idx ->Yl s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
  Definition Yee2 f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "htab_new").
Definition Yee3:=map strlit["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition Yee4 f:=existsb(fun k=>bool_decide(f=k))(Yee3++[strlit "trap_with"]).
Example checked_factory_family:forallb(YaD(YdUE(strlit "EvmErr"))Yee4)(functions guestAst)=true/\ forallb Yee4 Yee3=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yee5(b:prog 64):=forallb(fun k=>forallb(Qag.entry_ok k Yee2)(functions guestAst) &&keeps_key k Yee2 b)Yha.
Example keys_alloc:Yee5(Yh guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_htab:Yee5(Yh guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_te:Yee5(Yh guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:Yee5(Yh guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
  Definition Yee6:=fold_left YrI(map strlit["memzero";"te_new";"msg_new"])YctZ.
Lemma Yee7 {F} low:@YtF(YaJ low)F Yee6.
Proof. exact(Yp4 YrI(@YtF(YaJ low)F)(@YE3 _(Yts low)F)_ YctZ(Ycta low)). Qed.
Definition Yee8(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition Yee9(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma YeeA {F}(env:bool)(s t:state 64 F)ret:code s=Yi ->evaluate(Yee9 env,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\(w2n m<=w2n Yy ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[Yee9]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(Ybwl s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YeeB {F}(s t:state 64 F)f args b ls rt r:code s=Yi ->List.In f Yee3 ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(YeI _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdUG _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Section Factories.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>YlW bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(Yedz start bo arr pl rows n bs cells).
Definition YeeC f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "htab_new") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").
  Local Abbreviation sites:=(Yedw prefix_leaf Yol(Ydv false)).
  End Factories.
End Qb1K.
Module QPt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ QQ Qad Qae QaT QaL Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import SourceSemantics.
Local Opaque guestAst.
Import Qaa QZ Qau QaZS QaZR Qdc QoV QhJ.
  Theorem YeeD {F}(s t:state 64 F)hp bo arr idx rv:mapped s ->Yn s hp ->YLu s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->let slot:=(arr+idx*n2w 16)%w in exists next,globals t=globals s|+(strlit "heap_ptr",ValWord next) /\ w2n hp+8<=w2n next<=w2n Yy/\ memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M Hp(oldhp&buf&bs&tab&H&Sk&Lo&Sp& (Bo&BoEnd& (old&Ptr&Fit&Hi) &Flds) &Rows)Ix Run slot.
unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
rewrite Hp in Ptr;injection Ptr as<-.
destruct(Flds 56 arr(or_introl eq_refl))as(_&A).
destruct(Flds 64 idx(or_intror(or_introl eq_refl)))as(_&K).
destruct(Ycxk s t rv Run)as(len&Len).
destruct(YcxZ s t hp len rv M Hp Hi Len Run)as(pub&fin&next&Publish&Mt&Gt&Gp&Dom&Byte&Blob&Nn&Room&Limit&Keep).
assert(Fields:forall off w,off+8<=72 ->Yan s bo off w ->Yan pub bo off w).
{ intros off w Inside(D&W);split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact W|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yq;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(Ycxd pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G&Count&Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.
Import QcM QaZU.
Lemma YeeE {F}(s t:state 64 F)bo arr idx rv:mapped s ->YE9 s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YE9 t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp&key&log&bs&tab&H&Sk&J&Cap&Low&Before&End&Gap& (B&BoEnd& (old&Ptr&Fit&Hi) &Fields) &Rows)Count Run.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&I).
destruct(Ycxk s t rv Run)as(len&Len).
destruct(Ycxf s t hp bo arr idx bs tab(journal_output_regions key log bo arr)len rv M H Hi Len B A I ltac:(lia)Fit Count(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) (or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Rows Run)as(next&Hp&Size&G&Inc&Addr&Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first[split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.
Import QaQ.
Lemma YeeF {F}(s t:state 64 F)hp bo arr idx rv:mapped s ->Yn s hp ->YLu s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->forall b len,w2n b+len<=w2n hp ->YU b len bo 72 ->YU b len arr 128 ->forall a,YD b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(YeeD s t hp bo arr idx rv M H Output Ix Run)as(next&G&Span&Count&Keep).
destruct Output as(h&buf&bs&tab&Old&Sk&Lo&Gap& (B&BoEnd&top&Fields) &Rows).
destruct top as(q&Q&Fit&Hi).
unfold Yn in H,Old;rewrite H in Old,Q;injection Q as<-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold YU in Out,Arr;unfold YD in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.
Import Qat QbV QdY.
Lemma YeeG {F}(s t:state 64 F)hp bo arr idx rv owns items:mapped s ->Yn s hp ->YLu s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->Yeq s hp owns items ->owns bo 72 ->owns arr 128 ->exists next,Yn t next/\w2n hp<=w2n next<=w2n Yy/\Yeq t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(YeeD s t hp bo arr idx rv M H Out Ix Run)as(next&G&Span&Count&Frame).
exists next;split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YyO s t hp next owns items Group ltac:(lia)D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready&Apart).
destruct(Ydw s hp q b len Ready Seg)as(_&End).
apply(YeeF s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold YU in*;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold YU in*;tauto.
Qed.
End QPt.
Module QUW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qp9 Qqm QbO QdO Qbi QcC QcF Qaa Qat QbV Qa9 QaQ Qab Qae Qbm QaT Qau QZ.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QPt QhJ QcM QQ QT QZ Qaa.
Local Lemma YeeH {F}(s t:state 64 F)bs(hp:word64)items:w2n bs+80<=w2n hp ->memaddrs t=memaddrs s -> (forall a,YD bs 80 a ->memory t a=memory s a) ->List.Forall2(YaU s bs)(block_rows++[YaL])items ->List.Forall2(YaU t bs)(block_rows++[YaL])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[YaL])in*.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows YaL List.app List.In]in H.
repeat destruct H as[<-|H];try(vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((Dom&Slot) &Width&Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold Yl in*;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.
Theorem YeeI {F}(s t:state 64 F)bs pl rows n bo arr idx rv:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YE9 s bo arr idx ->w2n idx<8 ->YJT s bs pl rows n bo arr ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YJT t bs pl rows n bo arr/\ forall hp top segments records zones,Yn s hp ->Yn t top ->Y66 s hp bs segments records zones ->Y66 t top bs segments records zones.
Proof.
intros M Bs J Ix(hp&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Run.
pose proof(Ycxt _ _ _ _ J)as Out.
destruct(J)as(old&key&l&bs0&tab&Old&Sk&L&Cap&Low&Before&End&Gap&Fields&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Read as(Bs0&Tab&Sp&Head&TabEnd&Away&Contents);rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YeeF s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(YeeD s t hp bo arr idx rv M H Out Ix Run)as(top&Gl&Grow&Count&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(BoR:YDn bs pl rows n log bo arr buf bo 72)by(unfold YDn,YbE,journal_output_regions,YLt;auto 12).
assert(ArrR:YDn bs pl rows n log bo arr buf arr 128)by(unfold YDn,YbE,journal_output_regions,YLt;auto 12).
destruct(YeeG s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)as(next&Next&Span&NewGroup).
unfold Yn in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as<-.
assert(Header:forall a,YD bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YU in*;tauto.
- specialize(Away arr 128(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold YU in*;tauto. }
assert(ReadyTop:YaB t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Ygu s t hp top _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl D B _).
intros b len a Seg Cell.
destruct(Ydw s hp r b len(conj Base(conj W(conj Wide Content)))Seg)as(Begin&Bound).
apply(Keep b len Bound);[unfold YU;right;lia|unfold YU;right;lia|exact Cell].
}
assert(Binding:List.Forall2(YaU t bs)(block_rows++[YaL])items)by(exact(YeeH s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Gl,FLOOKUP_UPDATE;exact Log|split;[rewrite Gl,FLOOKUP_UPDATE;exact Buf|]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|]]]].
split;[exact NewGroup|split;[exact ND|split]].
+intros b len Seen;specialize(Bounds b len Seen);lia.
+split;[rewrite Gl,FLOOKUP_UPDATE;exact Index|split;[exact Width|split;[exact Order|split]]].
*exact ReadyTop.
*split;[|exact Scratch].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
-- exact(Apart b len c k(or_introl Prefix)Segment).
-- right;pose proof(Ydw s hp r c k Ready Segment)as(_&Bound);lia.
-- exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros h z segments records zones Old Top(Peers&IndexView).
unfold Yn in Old,Top;rewrite H in Old;injection Old as<-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as<-.
split.
+intros other B' R' q In.
assert(other=items)by(exact(Yv9 t top top bs _ other items B' Binding R' (fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q.
assert(q=r).
{ apply(Yba t top top q r(YaQ t top q Q) (YaQ t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QUW.
Module Q2E.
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
Import Qam Qdh Qbe Qagm QaQ QgI.
Open Scope N_scope.
Lemma YeeJ {F}(s t:state 64 F)bo off name r:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->evaluate(accumulate off name,s)=(r,t) ->globals t=globals s/\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[Ybc(strlit "bo")off;Var Local name]:exp 64)in*.
pose proof(YdQ s(strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _<-;auto].
destruct(Yyk s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _<-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Q2E.
Module Qb1L.
Import alist.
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
Import QaA QQ QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK Qt3 QOl QoV QCg QeP Qau QlG.
Lemma YeeK {F}(s t:state 64 F)off v bo arr idx: (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->YLu s bo arr idx ->YLu t bo arr idx.
Proof.
intros Before O Run(hp&buf&bs&tab&H&Sk&Low&Gap&Fields&Rows).
pose proof Rows as(B&Slot&Floor&TabGap&Fit&Sep&Shape).
pose proof(Sep bo 72(or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold YU in Apart.
pose proof(Ycuz s t bs off tab v B O ltac:(lia)Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp,buf,bs,tab;split;[unfold Yn;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo&Ends& (old&Pr&Span&Hi) &V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size&D&W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply Yq;pose proof(w2n_lt old);lia).
unfold Yl;rewrite(proj2(Ycuz s t bs off _ v B O ltac:(rewrite Addr;lia)Run));exact W.
- apply(Ycur s t hp bs tab _ Rows ltac:(now rewrite G)Dom Byte).
intros a Room _;exact(proj2(Ycuz s t bs off a v B O Room Run)).
Qed.
Lemma YeeL {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(YpM,s)=(None,t) ->YLu s bo arr idx ->YLu t bo arr idx.
Proof.
intros Before M Run S;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ye6Y z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(YeeK en z(n2w 1)val bo arr idx);[exact Before|unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(Ye6Y s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End Qb1L.
Module QxA.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QlG Qb1L QoV QeP Qcb QcM QZ.
Lemma YPv {F}(s:state 64 F)bo arr pl rows n bs cell idx:YbR s bo arr pl rows n bs cell ->Yl s bo 64=panSem.Word idx ->YLu s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(Ycxt _ _ _ _ J).
Qed.
Lemma YeeM {F}(s:state 64 F)bo arr idx:YLu s bo arr idx ->Yl s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
End QxA.
Module Q3e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qp9 Qqm QdO Qbi QcC QcF Qb5 Qat QbV QdY Qa9 QaQ Qab Qae Qbm QaT Qau.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QT.
Import QUW Qbe.
Theorem YeeN {F}(s t:state 64 F)bs pl rows n bo arr hp top:Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YD bs 80 a ->memory t a=memory s a) -> (forall log buf items,Yeq s hp(YDn bs pl rows n log bo arr buf)items ->List.Forall2(YaU s bs)(block_rows++[YaL])items ->forall q,List.In q items ->YaB s hp q ->forall b len,YV q b len ->forall a,YD b len a ->memory t a=memory s a) -> (forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo q)) ->YaB s hp q ->forall b len,YV q b len ->forall a,YD b len a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YJT s bs pl rows n bo arr ->YJT t bs pl rows n bo arr/\forall parts records zones,Y66 s hp bs parts records zones ->Y66 t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix(h&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Next:Yeq t top(YDn bs pl rows n log bo arr buf)items).
{ apply(YyO s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy&Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:YaB t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Ygu s t hp top _ _ _(table_lanes r)_ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index(conj Base(conj W(conj Wide Content)))b len Seg a Cell). }
assert(Binding:List.Forall2(YaU t bs)(block_rows++[YaL])items)by(exact(QUW.YeeH s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+intros b len Seen;specialize(Bounds b len Seen);lia.
+split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
*exact(Apart b len c k(or_introl Prefix)Segment).
*right;pose proof(Ydw s hp r c k Ready Segment)as(_&Bound);lia.
*exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros parts records zones(Peers&IndexView).
split.
+intros other B' R' q In.
assert(other=items)by(exact(Yv9 t top top bs _ other items B' Binding R' (fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q;assert(q=r).
{ apply(Yba t top top q r(YaQ t top q Q) (YaQ t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Q3e.
Module Q3f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qp9 Qqm QbO QdO QcC QcF Qb5 Qat QbV Qa9 QaQ Qab Qae QaT Qau.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QT.
Import Qbe.
Import Q3e.
Theorem YeeO {F}(s t:state 64 F)bs pl rows n bo arr hp top low:Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YJT s bs pl rows n bo arr ->YJT t bs pl rows n bo arr/\forall parts records zones,Y66 s hp bs parts records zones ->Y66 t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(YeeN s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a[L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:YDn bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))by(unfold YDn,YbE;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_&Sep).
pose proof(Ydw s hp q b len Rdy Seg)as(Min&Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep(n2w 88)(w2n bs+80-88)b len Front Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&_&Key&_&Order&R&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(q=r)by(apply(Yba s hp hp q r(YaQ s hp q Ready) (YaQ s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(Ydw s hp r b len Ready Seg)as(Begin&Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End Q3f.
Module Q3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 Qld QeB QeH Qp9 Qqh QJ Qae Qaa Qab QQ QT Qad Qnb.
Open Scope N_scope.
Import Qau QZ Qcb.
Import Qh5.
Import Qnb Q3e QbV Qa9 Qat Qqm QaT Qbi Qbm QeX Qb5.
Lemma YeeP {F}(s t:state 64 F)hp top bs tab owns:YzY s hp bs tab owns ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w -> (forall a,YaB s hp(YnT tab a) ->forall b len,YV(YnT tab a)b len ->forall x,YD b len x ->memory t x=memory s x) ->YzY t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(Ycm4 s hp bs tab owns R)as(a&Ready&Apart).
destruct Ready as(Base&Width&Wide&Content).
assert(New:YaB t top(YnT tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content)))b len Seg x In). }
destruct R as(Bs& (D&W) &Floor&Gap&Fit&Sep&_).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold Yl in*;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(Ycm5 t top tab a owns New Apart).
Qed.
Theorem YeeQ {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) -> (forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) -> (forall a,YD bs 80 a ->memory t a=memory s a) -> (forall log buf items,Yeq s hp(YDn bs pl rows n log bo arr buf)items ->List.Forall2(YaU s bs)(block_rows++[YaL])items ->forall q,List.In q items ->YaB s hp q ->forall b len,YV q b len ->forall a,YD b len a ->memory t a=memory s a) -> (forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo q)) ->YaB s hp q ->forall b len,YV q b len ->forall a,YD b len a ->memory t a=memory s a) -> (forall tab,Yl s bs 72=Word tab ->forall a,YaB s hp(YnT tab a) ->forall b len,YV(YnT tab a)b len ->forall x,YD b len x ->memory t x=memory s x) -> (forall dir parts records zones floor,YcW s hp dir parts records zones ->Y66 s hp bs parts records zones ->YxE dir records zones floor ->w2n arr+128<=floor<=w2n hp ->YcP parts records zones cell 8 ->forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys(Payload& (idx&Journal) &Index&h&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
pose proof(proj1 Dir)as Old;unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Journal as(h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
assert(Names:forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold Yha;cbn[List.In];tauto.
destruct(YeeN s t bs pl rows n bo arr hp top H Top(proj1 Span)ltac:(lia)D B Header Peer Builder ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex&Transport).
split.
- split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yl;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
*destruct Out as(Bo&Width& (q&Ptr&Fit&Lim) &Fields);rewrite H in Ptr;injection Ptr as<-.
split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz&Dom&Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yl;rewrite OutputWord;[exact Value|destruct In as[[=E _]|[[=E _]|[]]];lia].
*apply(YeeP s t hp top bs tab _ Read(proj1 Span)ltac:(key_eq Names)D B).
-- apply Header;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(YqC s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
*split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Q3p.
Module QCB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 QeB QeH Qp9 Qqh QJ Qae Qaa Qab QQ QT Qad.
Open Scope N_scope.
Import Qau QZ Qcb.
Import Qh5.
Import QbV Qa9 Qat Qqm QaT Qbi Qbm QeX Qb5 Q3p QeH.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell:word 64 ->Prop:= |read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell(pl+n2w off)%w|read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell(bo+n2w off)%w|read_block a:YD bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a|read_table tab b len a:YaB s hp tab ->YV tab b len ->YD b len a -> ((exists log buf items,Yeq s hp(YDn bs pl rows n log bo arr buf)items/\ List.Forall2(YaU s bs)(block_rows++[YaL])items/\List.In tab items) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo tab)) \/exists dir arrays,Yl s bs 72=Word dir/\tab=YnT dir arrays) ->catalog_read_word s hp bs pl rows n bo arr cell a|read_directory dir parts records zones floor b len a:YcW s hp dir parts records zones ->Y66 s hp bs parts records zones ->YxE dir records zones floor ->w2n arr+128<=floor<=w2n hp ->YcP parts records zones cell 8 ->YeW s hp dir parts records zones b len ->YD b len a ->catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem YeeR {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(YeeQ s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma YeeS {F}(s:state 64 F)hp bs pl rows n bo arr cell:Yn s hp ->YbR s bo arr pl rows n bs cell ->forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp((Bs&PlLo&PlEnd&_) & (idx&h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read) &_).
unfold Yn in Old;rewrite Hp in Old;injection Old as<-.
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
destruct Out as(_&_& (q&Ptr&Fit&_) &_);unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold YD in C;lia.
- destruct(Ydw s hp r b len Ready S);unfold YD in C;lia.
- pose proof(Yon s hp dir parts records zones Cat b len Piece);unfold YD in C;lia.
Qed.
End QCB.
Module Qb1M.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QQ Qak QbY Qcb QZ Qae Qad Qab Qnx Qh5 Qas QaM Qa5 QET Qbl.
Import extra.
Import Qaj QvP QFu Qby QaH.
Import Qag Qdc ProtectedGlobal.
Import Qhy QaX QaT.
Import lemmas.
Import QhI Qat QfS Qa9 QbX QtV QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qb1G.
Import Qb1H.
Import Quj QPP QQh Qow QCu Qcs QF7 QtL Qkz QVW.
Import Qa3 FrameIterationWork.
Import QaYw QaNd Qb1J Qb1K QFu QCB QaYF QatS Qag Qcb Qbl QaM Qb1I Qdx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Frozen.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>YlW bo arr pl rows n bs cells s).
Definition YeeT(t:state 64 F):=mapped t/\be t=be m/\(exists top,Yn t top/\w2n h0<=w2n top<=w2n Yy) /\ (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\ (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,Yx x=Yx t/\YeeT x.
Lemma frozen_same s t:Yx t=Yx s ->frozen s ->frozen t.
Proof. intros E(x&Ex&Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:Yj t=Yj s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold Yx;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma YF8 t:mapped t ->be t=be m ->frozen t ->YeeT t.
Proof.
intros Mt Bt(x&E& (Mx&Bx& (top&Top&Span) &Reads&Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yn;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma YKz t:YeeT t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.
Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:Yn m h0.
Lemma YeeU t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(YF8 t Mt Bt Ft)as(_&_& (top&Top&Lo&Hi) &Reads&Keys).
destruct Im as(Out&All);destruct Cells as(c0&C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->YbR t bo arr pl rows n bs c).
{ intros c Hc;apply(YeeR m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt); [exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(Yee0 t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold Yl;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(Yee1 m bo arr _ Out).
Qed.
Lemma YeeV c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(YeeS m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.
  Lemma YeeW u t hu:YeeT u ->Yn u hu ->mapped t ->be t=be m -> (exists top,Yn t top/\w2n hu<=w2n top<=w2n Yy) -> (forall a,w2n a+8<=w2n hu ->memory t a=memory u a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->YeeT t.
Proof.
intros(_&_& (top&Top&Lo&_) &Reads&Keys)Hu Mt Bt(top' &Top' &Lo' &Hi')Low K.
unfold Yn in Top,Hu;rewrite Hu in Top;injection Top as<-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(YeeV c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
  Lemma YeeX u t:YeeT u ->mapped t ->be t=be m ->globals t=globals u -> (forall a,w2n a<w2n h0 ->memory t a=memory u a) ->YeeT t.
Proof.
intros(_&_& (top&Top&Span) &Reads&Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yn;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(YeeV c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.
  Lemma YeeY {F}(u t:state 64 F)f args b ls rt ret hu:YeeC f=true ->mapped u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yn u hu ->w2n hu<=w2n Yy -> (exists top,Yn t top/\w2n hu<=w2n top<=w2n Yy) /\ (forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\ (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold YeeC in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs&_&L&_).
assert(Body:exists g,(exists ps sh,FLOOKUP Yi f=Some(ps,(Yh g,sh))) /\Yee5(Yh g)=true/\ (f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=YPt k) /\ (f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=Yee8 env/\Yh g=Yee9 env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g& (ps&sh&Fn) &Kg&Blk&Ctor).
assert(Eb:b=Yh g)by exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 Yha ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold Yee5 in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);apply Bool.andb_true_iff in Kg as(Cl&Sf).
exact(Yao _ _ Cl(Yh g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(Yctb k u t args b ls rt ret(w2n hu)(Ye84(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(Yctb k u t args b ls rt ret(w2n hu)(Ye84(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Ctor Fc)as(env& -> &_).
assert(Floor:Yee6(Yee8 env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(Yee7(w2n hu)(Yee8 env)Floor vs b ls rt L'(dec_clock u)t ret Mu(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(Yctb k u t args b ls rt ret(w2n hu)(Ye84(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(Yctb k u t args b ls rt ret(w2n hu)(Ye84(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Ctor Fc)as(env&_&Eg);rewrite Eb,Eg in Run.
destruct(YeeA env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p&P&Keep).
assert(Hs:Yn(set_locals ls(dec_clock u))hu)by exact H.
unfold Yn in P,Hs;rewrite Hs in P;injection P as<-.
intros a Lo;exact(Keep Limit a Lo).
Qed.
Local Abbreviation full:=(Ydv false).
  Local Abbreviation body:=(before_mark Yol(Ydv false)).
Local Abbreviation sites:=(Yedw prefix_leaf Yol body).
  Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yj t=Yj s ->P s ->P t.
Variable target:prog 64.
End CutSpine.
Section Sites.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:YlW bo arr pl rows n bs cells m.
Hypothesis H0:Yn m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
End Sites.
  End Qb1M.
Module Qb1N.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qac Qaf Qc0 Qak QbY Qae Qad Qav Qab Qnx Qh5 Qas QaM Qa5 Qax QET Qbl.
Import extra.
Import QbK QvP QFu Qby QaH Qaa.
Import Qfm Qdc QdC ProtectedGlobal.
Import QaX Qaq QaT.
Import lemmas.
Import QhI Qat QfS Qa9 QbX QfF Qgk Qbk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qca QcK Q5r.
Import QiB Qa2 Qa7 Qbe QdV Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QAU QUk QgV.
Import ffi.
Import QaRX Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qeh Qb1G.
Import Qb1H.
Import Quj QPP QQh Qow QCu Qcs QF7 QtL Qkz QVW.
Import Qa3 FrameIterationWork.
Import Qb1M Qb1J Qb1K QFu QCB SiteTracker Qc0 QdC Qdc Qfm Qav Qbl QdV Qs5 Qad Qax Qbt QJa QAU QbK Qdx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YeeZ f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit["te";"m";"al_addrs"].
Definition Yeea(a:exp 64):=match a with|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition Yeeb(p:prog 64):=match p with panLang.Store a _=>Yeea a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition Yeec(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition Yeed(env:list varname)(a:exp 64):=match a with|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env&& (w2n c<=?4096) |Var Local x=>existsb(fun k=>bool_decide(x=k))env|_=>false end.
Lemma Yeee env(a:exp 64):Yeed env a=true -> (exists x,a=Var Local x/\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env/\w2n w<=4096).
Proof.
unfold Yeed;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H&Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k&In&E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with|Seq a b=>fr env a&&fr(Yeec a env)b|If _ a b=>fr env a&&fr env b|While _ b=>fr(Yeec b env)b|Dec y _ _ b=>fr(drop y env)b|DecCall y _ f _ b=>fr(if YeeZ f then y::drop y env else drop y env)b|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end|panLang.Store a _=>negb(Yeea a) ||Yeed env a|_=>true end.
Definition Yeef {F} low(env:list varname)(s:state 64 F):=forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n Yy.
Lemma Yeeg {F}(s u:state 64 F)low env pr:Yeef low env s -> (forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->Yeef low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I&Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.
  Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=Yi ->YeeZ f=true ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->Yn s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs&_&L&_).
assert(Hs:Yn(set_locals ls(dec_clock s))hp)by exact H.
unfold YeeZ in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(Yed _ _ _ _ _ _ _ _ Yey L')as(nv&_&Ln& ->).
destruct(Yd8(set_locals ls(dec_clock s))u nv val C ltac:(unfold Ya;exact Ln)Run)as(p&P&_&_& -> &_).
unfold Yn in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(Yal _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yn in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(Yal _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(Ybwl(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yn in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.
Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->YeeZ f=true ->exists hp,Yn s hp/\low<=w2n hp<=w2n Yy.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->Yeef low env s ->lchild p s q u ->exists env',fr env' q=true/\Yeef low env' u.
Proof.
intros At A O L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yeeg s _ low env _ O);intros k K;apply Yhx;exact(YtA x k K)].
- exists env;split;[tauto|exact O].
- exists(Yeec p env);split;[tauto|apply(Yeeg s u low env _ O)].
intros k K;exact(YeO k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yeec p env);split;[exact A|apply(Yeeg s _ low env _ O);intros k K;reflexivity].
- exists(Yeec p env);split;[cbn[fr];unfold Yeec;rewrite filter_idem;exact A|].
apply(Yeeg s u low env _ O);intros k K.
rewrite(YeO k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(Yeeg s _ low env _ O)].
intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
- exists(if YeeZ f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yeef low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yeeg s _ low env _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(YeeZ f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->Yeef low env e ->lreach b e q u ->exists env',fr env' q=true/\Yeef low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.
Local Abbreviation body:=(before_mark Yol(Ydv false)).
Local Abbreviation sites:=(Yedw prefix_leaf Yol body).
  Fixpoint Yeeh(p:prog 64):bool:=Yeeb p||match p with|Seq a b|If _ a b=>Yeeh a||Yeeh b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>Yeeh b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>Yeeh b|_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with|Seq a b|If _ a b=>callees a++callees b|While _ b|Dec _ _ _ b=>callees b|DecCall _ _ f _ b=>f::callees b|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad||existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l)end.
Definition Yeei:=Eval vm_compute in iter 40(map fst(filter(fun d=>Yeeh(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f Yeei).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(YaD Yeeb clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(YaD no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yeej(p:prog 64):=match p with DecCall _ _ f _ _=>YeeZ f|_=>false end.
Example tracked_observer_checked:forallb(YaD Yeej Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:YFd body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr[]body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->Yeea a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(YOu _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(Yy5 no_mark clean clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(YeI Yeeb clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaR Yeeb clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(Y8 _ _ _ _ Lb))as Mk.
cbn[Yeeb]in Mk;congruence.
Qed.
Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->Yeea a=true ->exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->YeeZ f=true ->exists hp,Yn s hp/\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f args tl s Ls Tf.
destruct(Yqf Yeej body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Y8 _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA[]_ u body_fresh_checked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(Yeee env a Fq)as[(x& -> &In)|(x&w& -> &In&Fc)].
- destruct(Ok _ In)as(p&Lp&Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p&Lp&Lo&Hi).
assert(Off:YAp x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))by(cbn[YAp];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(YaeY x _ _ u p Off Lp)|].
rewrite Yq;[lia|change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.
Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:mapped m ->YlW bo arr pl rows n bs cells m ->Yeea a=true ->Yez body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YF8 bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst&A&Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _<-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
apply YKz;apply(YeeX bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
  End Qb1N.
Module Qb1O.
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
Import Qf0 QaQ QCI.
Definition destination_key:=panLang.Load One(message_slot 32).
Local Opaque destination_key.
End Qb1O.
Module Qb1P.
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
Import Qf0 QaQ QaZ Qs5.
Definition Yeek(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.
Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with|Seq a b=>destination_fields lo hi a&&destination_fields lo hi b|panLang.Skip=>true|Store a e=>match YAp(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&Yeek e|_=>false end|_=>false end.
End Qb1P.
Module Qb1Q.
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
Import QU QiB QaM QaX Qa2 Qa7 Qbe QbB QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qaas.
Definition recipient_choice:=match Yd2C with Seq _(DecCall _ _ _ _(Seq branch _))=>branch|_=>panLang.Skip end.
Definition recipient_test:=Cmp Equal(panLang.Load One(increment(strlit "tx")(n2w 152)))(Const(n2w 0)):exp 64.
Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End Qb1Q.
Module Qb1R.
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
Import QpL QaB QHh Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY QVE Qfe QgF QaGG.
Definition Yeel:=match find_binding(strlit "h")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Yeem:=match Yeel with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Yeen:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition Yeeo:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition Yeep:=discard "keccak256"[Yeen;Yeeo;loc "h"].
Definition Yeeq:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma Yeer:Yeel=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yeem/\ Yeem=Seq Yeep(Seq Yeeq(YbW4(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem Yees {F}(s t:state 64 F)ret st pad h out mark frame:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->YzR frame st pad h ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yeem,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 Yeer)in Run.
destruct(YaG Yeep _ _ _ _ eq_refl Run)as(u&Hash&After).
destruct(YaG Yeeq _ _ _ _ eq_refl After)as(v&Copy&Done).
unfold YbW4 in Done;destruct(YaG(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z&Release&Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(Ybx0 s u _ _ _ C Hash)as(len&Len).
pose proof(Ybng s u Yeen Yeeo(loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(Yil _ _ _ _ Hash)as Lu;pose proof(Yil _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(YbVx v z mark Cv Mv Release)as(_&Mem&G).
apply YbW5 in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YbIs u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb1R.
Module Qb1S.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN Qgh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yeet {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->YbEE s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D,L in Tail;cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_&&_)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
apply(YbEN entry z dst len ret C);try assumption;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qb1S.
Module Qb1T.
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
Import QU QiB Qda QaM Qdh QaX Qa2 Qa7 Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY Qb1R QaD1.
Definition Yeeu:=match find_binding(strlit "hl")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Yeev:=discard "rlp_encode_list_header"[Yeen;loc "payload"].
Example contract_header_shape:Yeeu=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq Yeev Yeel).
Proof. reflexivity. Qed.
Lemma Yeew {F}(s t:state 64 F)buf width:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(Yeev,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s Yeen=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold Yeen;cbn[eval extra.OPT_MMAP];rewrite(Ybj _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[Yeen;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ybgk st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k&_&_&G&Mem)end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End Qb1T.
Module Qb1U.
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
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qfe QgF Qb1R QcB.
Theorem Yeex {F}(s t:state 64 F)h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yeel,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 Yeer)in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,Yey in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(Yd8 st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yn s p)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yac h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(Yees b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yac h(n2w 32)));lia.
- unfold YzR,YiR,Yok;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
End Qb1U.
Module Qb1V.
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
Import QaB Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY Qfe QqD Qoe Qb1T Qb1U QcB.
Theorem Yeey {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yeeu,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Measure&Next& ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as<-.
rewrite C in Look;pose proof(YbEU YbEV YbEW(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbFK entry z payload result C L Measure)as(width&Small& ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaG Yeev _ _ _ _ eq_refl Next)as(u&Store&Tail).
destruct(Yeew b u buf width Cb ltac:(apply Yat;[discriminate|exact Buf])ltac:(apply YaS)Small BufRoom Store)as(G&Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(Yil _ _ _ _ Store)as Loc.
apply(Yeex u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cb).
- unfold Yn;rewrite Gu;exact Hp.
- exact Fit.
- unfold Yb5;rewrite Gu;exact Layout.
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(YbCO frame buf(memory b) (memory u)Keep Low).
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End Qb1V.
Module Qb1W.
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
Import QU QiB Qda QaM Qdh QaX QaN Qa2 Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qa1 Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qfe Qb1T QcB QgI Qb1V Q1N Q1M.
Definition Yeez:=YQj(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition Yef0:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)])Yeeu.
Definition Yef1:=Seq Yeez(Seq cursor_advance Yef0).
Definition Yef2:=match find_binding(strlit "w")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:Yef2=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance Yef1).
Proof. reflexivity. Qed.
Theorem Yef3 {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yef1,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaG Yeez _ _ _ _ eq_refl Run)as(v&Call&Rest).
destruct(YaG cursor_advance _ _ _ _ eq_refl Rest)as(u&Advance&Pay).
assert(Emit:evaluate(Y24(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq Yeez cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbEt s u p(loc "nonce")C P Pr Emit)as(n&Bound&NextP&G&Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val&last&Sub&Tail& ->).
destruct(Yyk _ _ _ _ Sub)as(payload& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
apply(Yeey b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yn u h);unfold Yn;rewrite G;exact Hp.
- change(Yb5 u st pad frontier);unfold Yb5;rewrite G;exact Layout.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybg(strlit "buf") (Y24(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaS.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybg(strlit "out") (Y24(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybg(strlit "mark") (Y24(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(YbCO frame buf(memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb1W.
Module Qb1X.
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
Import QU QiB Qda QaM QaX QaN Qa2 Qax Qa7 Qad Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qfe QcB Q1N Q1M Qb1W QRl.
Theorem Yef4 {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yef2,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Encode&Next& ->).
set(p:=(buf+n2w 9)%w)in*.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEs entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k&Bound& -> &G&Writes).
change(1<=k<=21)in Bound.
destruct(YaG cursor_advance _ _ _ _ eq_refl Next)as(u&Advance&Tail).
destruct(YbFE s z u p k P Advance)as(NextP&Gu&Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
apply(Yef3 u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yn;rewrite Glob;exact Hp.
- unfold Yb5;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybg(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybg(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite(Ybg(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Mark].
- rewrite Mu;apply(YbCO frame buf(memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb1X.
Module Qb1Y.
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
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qex Qgh Qa1 Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qfe QcB Qb1X.
Theorem Yef5 {F}(s t:state 64 F)hp out st pad frontier ret frame:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yh guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK L0)as ->.
destruct(YmR(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(Yd8 a z(n2w 64)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yn s base)in At;unfold Yn in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yac hp(n2w 64))in*;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&end_&V&Tail& ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaS.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybj _ _ _ _ Buf)in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in*end.
apply(Yef4 u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yn;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb5;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply Yat;[discriminate|exact Buf].
- apply YaS.
- repeat(apply Yat;[discriminate|]);exact Out.
- unfold u,b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016)in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u)with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qb1Y.
Module Qb1Z.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qac Qaf Qc0 Qak QbY Qcb Qae Qad Qav Qab Qnx Qh5 Qas QaM Qa5 QET Qbl.
Import extra.
Import QaV QbK QvP QFu Qby QaH.
Import Qag Qdc QdC ProtectedGlobal.
Import QaY QaX Qaq QaT.
Import lemmas.
Import Qan QhI Qat QfS Qa9 QbX QfF Qgk Qbk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qca QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qeh Qb1G.
Import Qb1H.
Import Quj QPP QQh Qow QCu Qcs QF7 QtL Qkz QVW.
Import Qa3 FrameIterationWork.
Import Qb1M Qb1N Qb1J Qb1K QFu QCB SiteTracker Qc0 QdC Qdc Qav Qbl Qad QbK Qdx Qag Qago QatS QaQ Qfe QgF QDB QcB Qb1Y Qr7 Qbe Qan QaY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yef6(e:exp 64):option varname:=match e with|Var Local x=>Some x|Op asm.Add(Var Local x::_)=>Some x|_=>None end.
Definition YeON(f:funname)(args:list(exp 64)):option varname:=if bool_decide(f=strlit "memcpy")then match args with d::_=>Yef6 d|_=>None end else if bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")then match args with[_;_;d]=>Yef6 d|_=>None end else None.
Definition call_names:=map strlit["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match YeON f args with|Some x=>negb(memb x call_names) ||memb x env|None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with|Seq a b=>fw env a&&fw(Yeec a env)b|If _ a b=>fw env a&&fw env b|While _ b=>fw(Yeec b env)b|Dec y _ _ b=>fw(drop y env)b|DecCall y _ f args b=>dest_ok env f args&&fw(if YeeZ f then y::drop y env else drop y env)b|panLang.Call o f args=>dest_ok env f args&&match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end|_=>true end.
Local Abbreviation body:=(before_mark Yol(Ydv false)).
Example body_writers_tracked:fw[]body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with|panLang.Call _ f args|DecCall _ _ f args _=>match YeON f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p||match p with|Seq a b|If _ a b=>has_call_mark a||has_call_mark b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_call_mark b|_=>false end.
Definition Yef7:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition Y9v f:=negb(memb f Yef7).
Example call_clean_marks:forallb(YaD call_mark Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(YaD no_mark Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark Y9v body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yef8:=map strlit["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l))end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::Yef8).
Definition Yef9 f:=memb f writer_family.
Example writer_family_closed:forallb(YaD(YdUE(strlit "EvmErr"))Yef9)(functions guestAst)=true/\ forallb Yef9 Yef8=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YefA(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qag.entry_ok k allow)(functions guestAst) &&keeps_key k allow b)keys.
Definition YefB:=Eval vm_compute in fwd_iter 30(map strlit["trap_with";"memcpy";"keccak256"]).
Definition YefC f:=memb f YefB.
Example memcpy_keys:YefA YefC(strlit "heap_ptr"::Yha)(Yh guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:YefA YefC(strlit "heap_ptr"::Yha)(Yh guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:YefA Yef9 Yha(Yh guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YefD f:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qag.entry_ok k YefD)(functions guestAst) &&keeps_key k YefD body)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YefE {F}(s t:state 64 F)f args b ls rt r:code s=Yi ->List.In f Yef8 ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(YeI _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdUG _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Lemma YefF {F}(u z:state 64 F)args b ls rt r low:code u=Yi ->QJ.entry_call u(strlit "memcpy")args b ls rt -> (forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->low<=w2n dv/\w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo&Room&Fit).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YYC en z dv(w2n nv)r ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.
Lemma YefG {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=Yi ->QJ.entry_call u(strlit "keccak256")args b ls rt ->FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 -> (forall a,R a ->w2n st+200<=w2n a/\w2n pad+136<=w2n a) -> (forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->w2n o+32<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro&Out).
set(frame:=Ye84 R(memory u)).
assert(Perm:YzR frame st pad ov).
{ unfold YzR,Yok;cbn[cells frame Ye84].
split;[|split];intros a Ra(Hi&Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(Ybnf en z st pad ov(w2n nv)r Cu Kst Kpd ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity) (w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.
Lemma YefH {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=Yi ->QJ.entry_call u(strlit "compute_contract_address")args b ls rt ->Yb5 u st pad YG ->Yn u hp ->w2n hp<=w2n Yy -> (forall a,R a ->w2n YG<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) -> (forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->w2n o+20<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\Yn z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP Yi(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)], (Yh guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro&Out).
set(frame:=Ye84 R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yef5 en z hp ov st pad YG r frame Cu Hp Fit Layout ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low ltac:(intros a Ra(Hi&Lo);pose proof(Out a Ra);unfold Yok in*;lia)(fun a _=>eq_refl)Run)as(Kept&Hz)end.
exact(conj Kept Hz).
Qed.
  Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->YeeZ f=true ->exists hp,Yn s hp/\low<=w2n hp<=w2n Yy.
Lemma YefI env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->Yeef low env s ->lchild p s q u ->exists env',fw env' q=true/\Yeef low env' u.
Proof.
intros At A O L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yeeg s _ low env _ O);intros k K;apply Yhx;exact(YtA x k K)].
- exists env;split;[tauto|exact O].
- exists(Yeec p env);split;[tauto|apply(Yeeg s u low env _ O)].
intros k K;exact(YeO k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yeec p env);split;[exact A|apply(Yeeg s _ low env _ O);intros k K;reflexivity].
- exists(Yeec p env);split;[cbn[fw];unfold Yeec;rewrite filter_idem;exact A|].
apply(Yeeg s u low env _ O);intros k K.
rewrite(YeO k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_&A);exists(drop key env);split;[exact A|apply(Yeeg s _ low env _ O)].
intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
- destruct A as(_&A);exists(if YeeZ f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yeef low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yeeg s _ low env _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(YeeZ f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem YefJ env q(u:state 64 F):fw env b=true ->Yeef low env e ->lreach b e q u ->exists env',fw env' q=true/\Yeef low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(YefI env' p s q u R A' O' L).
Qed.
End WriterTracker.
Local Abbreviation sites:=(Yedw prefix_leaf Yol body).
Definition YefK(args:list(exp 64)):=match args with d::_=>match Yef6 d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition out_shape(args:list(exp 64)):=match args with[_;_;Var Local x]=>memb x call_names|_=>false end.
Definition YefL(q:prog 64):=match q with|panLang.Call _ f args|DecCall _ _ f args _=> (negb(bool_decide(f=strlit "memcpy")) ||YefK args) && (negb(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")) ||out_shape args) |_=>true end.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(YOu _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y9v p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(Yy5 no_mark Y9v call_clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:Y9v f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(YeI call_mark Y9v call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaR call_mark Y9v call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Y8 _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma writer_dest_fresh q f args u x:reached body m q u ->YJ q f args ->YeON f args=Some x ->memb x call_names=true ->exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n Yy.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->YeeZ f=true ->exists hp,Yn s hp/\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(Yqf Yeej body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Y8 _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(YefJ body m(w2n h0)Cm HA[]q u body_writers_tracked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:YlW bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma YefM u t:YeeT bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m -> (exists top,Yn t top/\w2n h0<=w2n top<=w2n Yy) ->(forall a,R a ->memory t a=memory u a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->YeeT bo arr pl rows n bs cells m h0 t.
Proof.
intros(_&_&_&Reads&Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
Lemma YefN(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=Yi ->YefA allow keys(Yh g)=true ->evaluate(Yh g,set_locals ls(dec_clock u))=(r,t) ->forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold YefA in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yao _ _ Cl(Yh g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Hypothesis Im:YlW bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a.
Variables(st pad:word 64).
Hypothesis Layout:Yb5 m st pad YG.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c&Hc&Rd);exact(YeeV bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n YG<=w2n a.
Proof. intros(c&Hc&Rd);exact(Sponge c a Hc Rd). Qed.
  Lemma reached_sponge q u:reached body m q u ->Yb5 u st pad YG.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yaf _ _ Cs body m q u(proj1 Mm)Bs At)as(_&Gs).
destruct(Yaf _ _ Cp body m q u(proj1 Mm)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
  Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) -> (forall d rest x ak,args=d::rest ->Yef6 d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\ w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Lemma YefO q f args:YefL q=true ->YJ q f args -> (f=strlit "memcpy" ->YefK args=true) /\ (f=strlit "keccak256" \/f=strlit "compute_contract_address" ->out_shape args=true).
Proof.
intros A Here.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YefL]in A;apply Bool.andb_true_iff in A as(A1&A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.
Lemma frozen_memcpy_site q args:YefL q=true ->YJ q(strlit "memcpy")args ->memcpy_index_ok q args ->YcR body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YF8 bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YefE u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Yef8 map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj1(YefO q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold YefK in Sh;destruct(Yef6 d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:YeON(strlit "memcpy")(d::rest)=Some x)by(unfold YeON;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(YefF u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base&Room&Fit);split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YefN YefC _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YKz;apply(YefM m h0 bo arr pl rows n bs cells u t Cu).
- exact(YI _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yn;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
Lemma YefP(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as<-;cbn in N2;injection N2 as ->;reflexivity.
Qed.
Lemma frozen_keccak_site q args:YefL q=true ->YJ q(strlit "keccak256")args ->YcR body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YF8 bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YefE u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Yef8 map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(YefO q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:YeON(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(reached_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(YefG u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n YG)with 2701132496 in Ab;lia)ltac:(intros vs o Av N2;rewrite(YefP u x a1 a2 p vs o Lx Av N2);split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YefN YefC _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YKz;apply(YefM m h0 bo arr pl rows n bs cells u t Cu).
- exact(YI _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yn;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
End FrozenWriters.
  End Qb1Z.
Module Qb1a.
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
Import QaM Qdx Qha Qagm Qnx Qbl Qa5 QhI QbX.
Local Abbreviation body:=(before_mark Yol(Ydv false)).
Definition YefQ(high:bool)(q:prog 64):=match high,q with|false,Store _(RField 0(Var Local k)) |true,Store _(RField 1(Var Local k))=>bool_decide(k=strlit "enc") |_,_=>false end.
End Qb1a.
Module QI4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qab QT.
Open Scope N_scope.
Import Qau.
Import Qh5.
Import Qa9 Qat Qqm QaT Qbi Qbm Q3p.
Definition YefR {F}(s:state 64 F)hp bs pl rows n bo arr dst:=forall log buf items,Yeq s hp(YDn bs pl rows n log bo arr buf)items ->List.Forall2(YaU s bs)(block_rows++[YaL])items ->forall q,List.In q items ->forall b len,YV q b len ->~YD b len dst.
End QI4.
Module Qb1b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QaI QbY Qab Qnx Qh5 Qas QaM Qa5 QET Qbl.
Import extra.
Import QvP QFu Qby QaH.
Import Qdc ProtectedGlobal.
Import Qhy QaX QaT.
Import lemmas.
Import QhI Qat QfS Qa9 QbX QtV QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qb1G.
Import Qb1H.
Import Quj QPP QQh Qow QCu Qcs QF7 QtL Qkz QVW.
Import Qa3 FrameIterationWork.
Import QaYw QaNd Qb1M Qb1N Qb1Z Qb1J Qb1K QFu QCB Qli Qbl QaM Qdx QaI QvP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YefS(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition YefT p:=Yol p||YefS p.
Local Abbreviation full:=(Ydv false).
Local Abbreviation body:=(before_mark Yol(Ydv false)).
Local Abbreviation body_aa:=(before_mark YefT(Ydv false)).
Local Abbreviation sites_aa:=(Yedw prefix_leaf YefT body_aa).
Example body_aa_cut:body_aa=before_mark YefT body.
Proof. vm_compute;reflexivity. Qed.
  Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem YefU u p s:caller_path mark target u p s ->reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.
    Lemma YefV {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u/\YeEO YefT src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark YefT body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site&Path&Rel);destruct(YeEP _ _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma YefW {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(YefV m _ u R)as(src&Path& [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(YefT _);try discriminate E;injection E as -> ->;exact Path.
Qed.
Lemma YefX {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YBG _ _ _ _ Step);lia]. Qed.
    End Qb1b.
Module Qb1c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QaI QbY Qae Qab Qnx Qh5 Qas QaM QET Qbl.
Import extra.
Import QvP QFu Qby QaH.
Import Qdc ProtectedGlobal.
Import Qhy QaX Qcq QaT.
Import lemmas.
Import QhI Qat QfS Qa9 QbX QtV QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qb1G.
Import Qb1H Qdx Quj QPP QQh Qow QCu Qcs QF7 QtL Qkz QVW.
Import Qa3 FrameIterationWork.
Import QaYw QaNd Qb1b Qb1M Qb1N Qb1Z Qb1J Qb1K QFu QCB Qbl QaM Qcq Qa9 QaI QiZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma YefY {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(Ydv false).
Definition Yvg:=Eval vm_compute in match first_mark YefT(Ydv false)with Some p=>p|None=>panLang.Skip end.
Definition YNE:=match Yvg with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Example aa_node_shape:Yvg=DecCall(strlit "aa")One(strlit "htab_new")(YI6 20 32)YNE.
Proof. vm_compute;reflexivity. Qed.
Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yn m h0.
Hypothesis Im:YlW bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
End Constructor.
  Lemma Y34 {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YBG _ _ _ _ Step);lia]. Qed.
Local Abbreviation body_aa:=(before_mark YefT(Ydv false)).
Local Abbreviation sites_aa:=(Yedw prefix_leaf YefT body_aa).
  End Qb1c.
Module Qb1d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaW QaM Qa5 QaX QaN Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qbl Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QhC Qac QaQ QaY QaZ Qix Qaa QU QbC.
Import asm.
Import QaGM QaC QYC Q4w.
Import Q8S QaGN SiteTracker Qd0 QxC Qe0 QsI QaW QK1 Qb1Z Qb1N Qb1a QaN Qbg.
Lemma YefZ {F}(initial s t:state 64 F)keys:YbxY initial keys s ->evaluate(YbxP,s)=(None,t) ->YbxY initial keys t.
Proof.
intros(M&Keys& (k&K&R) &W)Run.
destruct(YbxV s t keys k M Keys K R Run)as(Kv&Room&Keep).
split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaN.Ybg(strlit "al_keys")YbxP eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma Yefa {F}(initial s t:state 64 F)keys:YbxY initial keys s ->evaluate(Y1E,s)=(None,t) ->YbxY initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One Ybwn(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While YbxX YbxP)(YbxT(strlit "i"))))),u)=(None,v))in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(x&a&X&A& ->).
destruct(Yd3 _ _ _ _ _ _ A)as(y&b&Y&B& ->).
destruct(Yd3 _ _ _ _ _ _ B)as(z&c&Z&C& ->).
destruct(Ya5 _ _ _ _ C)as(d&Loop&Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:YbxY initial keys st)by(apply(YbxZ initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(Ybxa initial _ d keys E Loop)as Mid.
destruct(Yc5 _ _ _ _ Next)as(w&V& ->).
apply(YbxZ initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite Yb18 by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.
Definition copy_site(high:bool):prog 64:=if high then copy_call YbxR(snd YbxS)(panLang.Const(n2w 32))else copy_call YbxQ(fst YbxS)(panLang.Const(n2w 20)).
Definition Yefb(p:prog 64):=match p with|panLang.Call _ f(a::_)=>bool_decide(f=strlit "memcpy") &&match Yef6 a with|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma Yefc {F} p(s u:state 64 F)high:lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites Yefb p).
Proof. intro P;apply(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma Yefd {F}(initial s u:state 64 F)keys high:YbxY initial keys s ->lreach(While YbxX YbxP)s(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbxU keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,YbxY initial keys x ->eval x YbxX=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(YbxP,dec_clock x)=(r,y) -> (r=None \/r=Some panSem.Continue) ->YbxY initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(YefZ initial(dec_clock x)y keys A E)|exfalso;exact(YfU YbxP eq_refl _ _ _ E)]. }
destruct(YdOA _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w& (Mx&Ks& (k&K&Room) &_) &_&_&Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad&_)|[Left|(mid&Put&Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(z&v&Edge&_)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad&_)|[Second|(z&E&Rest)]];[destruct high;discriminate Bad| |].
+destruct(lreach_first _ _ _ _ Second)as[(_& ->)|(z&v&Edge&_)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(Yil _ _ _ _ Put)).
exists k;unfold Ya;rewrite Loc;auto.
+pose proof(Yefc _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.
Lemma Yefe {F}(initial s u:state 64 F)keys high:YbxY initial keys s ->lreach(While YbxW Y1E)s(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbxU keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,YbxY initial keys x ->eval x YbxW=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(Y1E,dec_clock x)=(r,y) -> (r=None \/r=Some panSem.Continue) ->YbxY initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(Yefa initial(dec_clock x)y keys A E)|exfalso;exact(YfU Y1E eq_refl _ _ _ E)]. }
destruct(YdOA _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w&Ax&_&_&Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2")One Ybwn(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While YbxX YbxP)(YbxT(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(acc&_&D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad&_)|(ns&_&D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad&_)|(j&_&D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad&_)|[Loop|(z&_&Inc)]];[destruct high;discriminate Bad| |].
- eapply(Yefd initial _ u keys high);[|exact Loop].
apply(YbxZ initial x _ keys Ax(proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(Yefc _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.
Import Qnx Qa5 Qb1b Qb1J QFu Qh5 QdC Qae QrM QnG Qb1c.
Local Abbreviation body:=(before_mark Yol(Ydv false)).
Definition cut_key_tail:=before_mark Yol Ybxc.
Definition cut_key_fields:=before_mark Yol YRB.
Example copy_binding:exists args,binding_before_sites(YvV(strlit "al_keys"))Yefb body=Some(DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0)) (Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YbxW Y1E)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites Yefb cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:mapped en ->Ya en(strlit "al_keys")keys ->w2n keys<=w2n Yy ->lreach cut_key_tail en(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbxU keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(k&V&Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(mid&SetI&After)]];[destruct high;discriminate Bad| |].
{ pose proof(Yefc _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(Yc5 _ _ _ _ SetI)as(iv&_& ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad&_)|[Loop|(z&_&Tail)]];[destruct high;discriminate Bad| |].
- eapply(Yefe en _ u keys high);[|exact Loop].
split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact A]]|split]].
+exists 0;split;[apply Yat;[discriminate|apply YaS]|unfold YbxU;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia].
+reflexivity.
- pose proof(Yefc _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->reached body m(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbxU keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args&B).
destruct(YeYe _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid&Before&Rest).
pose proof(Y8 _ _ _ _(YAH _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(Yqf Yeej body m mid _(w2n h0)tracked_observer_checked(proj1 M)body_floor_checked ltac:(exists h0;split;[exact H|lia])Access eq_refl)as(keys&Ptr&_&Fit).
destruct(YmD _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val keys(proj1 Mm)eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(YI _ _ _ _ Run Mm)|apply YaS|exact Fit|exact Tail].
Qed.
Definition Yeff(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark YefT(Ydv false)).
Local Abbreviation sites_aa:=(Yedw prefix_leaf YefT body_aa).
Example ordinary_copy_sites:filter Yeff sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then[YbxR;snd YbxS;panLang.Const(n2w 32)]else[YbxQ;fst YbxS;panLang.Const(n2w 20)].
Lemma Yefg {F}(s:state 64 F)keys k high vs dv nv:Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->YbxU keys k ->extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) -> (forall d rest x ak,copy_args high=d::rest ->Yef6 d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\ w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold YbxU in Room;change heapEnd with 33806089704 in Room.
set(base:=Yg1 keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,Yg1;rewrite word_mul_n2w;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s YbxQ=Some(ValWord base))by(exact(Yvy s _ _ _ _ _ Keys K)).
assert(E:eval s YbxR=Some(ValWord(base+n2w 20)%w)).
{ unfold YbxR;cbn[eval extra.OPT_MMAP];unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;lazymatch goal with|-context[eval s ?e]=>destruct(eval s e)eqn:Src end;cbn[eval];intros V A N;try discriminate V;injection V as<-;cbn[nth_error]in A,N;injection A as<-;injection N as<-.
all:split;[intros d rest x ak[= <- <-] [= <-]Ak;unfold Ya in Keys;rewrite Keys in Ak;injection Ak as<-;lia|change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->List.In q sites_aa ->YJ q(strlit "memcpy")args ->memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:Yeff q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeff sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high& ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys&k&Keys&K&Room).
exact(Yefg u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qb1d.
Module QLC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX QbN QEX QnE QPM QP4 QCb QY QaP QbW Qab QaI.
Theorem Yefh {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u ->exists iter ls rv last,reached QG.entry_call start YdC iter/\reached YdC iter YHy u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Yln ls One/\ evaluate(Yln,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ Yj u=Yj last/\clock u=clock last.
Proof.
intros M Site;destruct(YeX _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ymq[seq_second;seq_first]YcpG _ _ _ _ _ YHy iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.
Lemma active_transaction_iteration {F}(s:state 64 F):Yam tx_guard s=true ->reached Yeb s YdC(dec_clock s).
Proof.
intros Active;unfold Yam in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,Yj v=Yj u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached QG.entry_call start Yln u ->evaluate(Yln,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma Yefi init head j:mapped start ->reached QG.entry_call start(Seq Yeb Yfs)init ->earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(Y1U _ _ _ Hist)as Loop.
assert(At:reached QG.entry_call start Yeb prior)by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(reached_trans _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(YeAa I Frame start lower Decode Body(dec_clock prior)s M Iter H0 Cut).
apply(Frame prior(dec_clock prior)eq_refl);apply(IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem Yefj en:mapped start ->reached QG.entry_call start Yae en ->lower<=clock en -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(YcpN start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yefh start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Yefi init head j M R Hist T(Seed init R))as Ih.
assert(Rd:reached QG.entry_call start Yln(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
exact(Frame last en(eq_trans Fen Fu)Iz).
Qed.
End Prefix.
End QLC.
Module QKy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG Qw5 Qxc QeH QdO Qe2 Qrq Qh9 QhW Qc1 Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbV Qbi QbE QcC Qdq QbO Qa0 QaT Qc2 Qbm QdY Qat Qau Qaz Qas Qcx Qab QU Qac Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Lemma Yefk {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra(regions:word 64->N->Prop)hp next:YcQ bs pl rows n bo arr tx log buf extra en ->Ya6 last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn en hp ->Yn last next ->w2n hp<=w2n next ->memaddrs last=memaddrs en ->be last=be en -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) -> (forall b len,regions b len ->extra b len \/ (88<=w2n b/\24<=len/\w2n hp<=w2n b/\w2n b+len<=w2n next)) ->YcQ bs pl rows n bo arr tx log buf regions last.
Proof.
intros(G&Bounds&ExtraApart)Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in*.
destruct G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaU last bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaU last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yeq last next owns(old++fresh)).
{ apply(YyO en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydw en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbE;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+intros top H b len E;unfold Yn in H;rewrite Stop in H;injection H as<-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+intros top os fs H B T Gr' item I.
destruct(Yrs last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_&_&Above&_)].
*exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
*pose proof(Ydw en hp item d size(proj1(proj1 Gr item I))Seg).
unfold YU;lia.
Qed.
Lemma Y3N {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:YcQ bs pl rows n bo arr tx log buf extra en ->Ya6 last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn en hp ->Yn last next ->w2n hp<=w2n next ->memaddrs last=memaddrs en ->be last=be en -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->YcQ bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(Yefk en last bs pl rows n bo arr tx log buf extra extra hp next L G H T Grow Dom Byte Old(fun _ _ R=>or_introl R)).
Qed.
Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcQ bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YD b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart) (hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkW en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeDK input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Dir Snap ltac:(intros b len R;pose proof(Ywb en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeDN input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd6P input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Y3N en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros b len a E[L H];destruct(EF b len E)as(A&B).
specialize(Bounds hp(proj1 Dir)b len E);apply Keep;lia.
Qed.
Import Qag QT QkH Qjp.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Lemma Yefl:keeps_key YaF YsS optional=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)_ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yefl Here));exact Nib.
Qed.
End QKy.
Module Qb1e.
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
Import QG QJ Qav Qbs QQ Qu3 Qan QmQ QcB Qmo QFB Qzn QKk QaX QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example early_sender_exclusion:forallb(YaD YeSj YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yefm {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YeSj YL6 a=true ->YeSj p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yefn {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YeSj p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yefm YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yefm YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yefm Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qag.
Theorem Yefo {F}(start alloc u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YFm alloc ->reached YFm alloc p u ->Yb5 u YcZ YcY YG.
Proof.
intros M B At Path;destruct(Yefn start alloc YFm M B eq_refl At)as(S&P&Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb5;rewrite(proj2(Yaf _ _ Cs _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_st")YWF YFm=true)Path)), (proj2(Yaf _ _ Cp _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_pad")YWF YFm=true)Path));auto.
Qed.
Theorem Yefp {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body u ->Yb5 u YcZ YcY YG.
Proof.
intros M B Site;destruct(YeX _ _ _ _ start u recovery_sender_route(proj1 M)Site)as(s&At&p&z& [= <-] &Edge&_& <-).
exact(Yefo start s z sender_body M B At(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
Qed.
End Qb1e.
Module Qb1f.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QcB Qad QT QaM QaB QaY QaA QU QmQ Qgh Qtg QaQ Qbe.
Local Opaque evaluate Yi.
Import QGu Qaex QvV.
Definition Yefq:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition Yefr:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq YbJS(panLang.Return(panLang.Const(n2w 0))).
Definition Yefs:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma Yeft {F} (s t:state 64 F)st pad frontier:code s=Yi ->Yb5 s st pad frontier ->evaluate(Yefq,s)=(None,t) ->Yb5 t st pad frontier.
Proof.
intros C(S&P&Bound)E;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb5;rewrite(Yao _ _ Cs(Yefq,s)C eq_refl _ _ E), (Yao _ _ Cp(Yefq,s)C eq_refl _ _ E);auto.
Qed.
Import QaWh Qdi.
Theorem Yefu {F} (s t:state 64 F)tx cid hp sender st pad frontier ret frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender -> (forall(entry last:state 64 F)value,reached YbJI s YbJJ entry ->code entry=Yi ->Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->Ya entry(strlit "out64")(hp+n2w 1)%w ->FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 72))) ->Yb5 entry st pad frontier ->evaluate(YbJJ,entry)=(Some(panSem.Return value),last) ->holds frame(memory entry) ->holds frame(memory last)) ->evaluate(YbJI,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(YcnC s t(strlit "pk")72 YbJL hp ret C Hp Hi ltac:(discriminate)eq_refl E)as(u&last&AtTag&Tail&Cu&Mark&Pk&Mu&Gu&Space&Cap&Names&Gt&Mt&_).
destruct(YdO Yefs YbJK u last ret(fun a b v R=>Y40 Yefs eq_refl a b _ R)Tail)as(v&Tag&Calls).
destruct(YG3(local_arg "pk")_ u v hp(w2n hp)1 Pk ltac:(lia)Tag)as(Lv&Gv&W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame(memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag)Cu).
assert(Lay:Yb5 v st pad frontier).
{ destruct Layout as(St&Pad&Rest);unfold Yb5;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=Yac hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next))by(rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(YaG Yefq(Seq Yefr release_return)v last ret eq_refl Calls)as(z&Pub&Suffix).
pose proof(Yeft v z _ _ _ Cv Lay Pub)as Lz.
pose proof(Yil _ _ _ _ Pub)as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub)Cv)as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(YbP _ _ _ _ _ Pub Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Rcall:reached YbJI s Yefq v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached YbJI s pc(set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(YkD _ _ _ _ Pub)]]]. }
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:Ya v(strlit "chain_id")cid)by(unfold Ya;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:Ya v(strlit "pk")hp)by(unfold Ya;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs)in A.
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Tv,Iv,(Ybj _ _ _ _ Pv)in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(YbJJ,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
split;[exact(YdNg entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as(Hz&Oz).
destruct(YaG Yefr release_return z last ret eq_refl Suffix)as(y&Address&Final).
pose proof(Yil _ _ _ _ Address)as La.
assert(Oy:holds frame(memory y)).
{ destruct(YbP _ _ _ _ _ Address Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Pz:Ya z(strlit "pk")hp)by(unfold Ya;rewrite Lpub,Lv;exact Pk).
assert(Outz:Ya z(strlit "out20")sender)by(unfold Ya;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Pz,Outz in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(Yh guestFn_sender_address_from_public_key,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
refine(YbJV entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia)Run frame Above _ _ Oz).
- unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K[_ Over];specialize(Below k K);lia. }
destruct(YaG YbJS _ y last ret eq_refl Final)as(end_&Release&Ret).
assert(My:Ya y(strlit "mark")hp)by(unfold Ya;rewrite La,Lpub,Lv;exact Mark).
destruct(YdNe y end_ hp(eq_trans(evaluate_code_invariant _ _ _ _ Address)Cz)My Release)as(Ptr&Mem).
destruct(YmR end_ last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qb1f.
Module Qb1g.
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
Import QT QJ QGu Qef.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QKf QJW Qoe QtC Qar QQ Qac QDB QgF QcB QaY Qfe QaQ QU.
Definition Yefv {F}(en:state 64 F) (a:word64) :=forall u,reached YbJJ en YbEY u ->exists hp fp sp,YaH u hp fp sp/\YbD hp fp sp/\w2n a+8<=w2n hp.
Definition Yefw {F}(en:state 64 F) (a:word64) :=forall u,reached YbJJ en hash_body u ->exists st pad frontier out n,Yb5 u st pad frontier/\w2n frontier<=w2n a/\ Ya u(strlit "out")out/\Ya u(strlit "n")n/\w2n a+8<=w2n out/\w2n out+32<=dimword 64.
Definition Yefx {F}(en:state 64 F) (a:word64) :=forall u t rv,reached YbJJ en Y7m u ->evaluate(Y7m,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Theorem Yefy {F}(en z:state 64 F)a rv:mapped en ->Yefv en a ->Yefw en a ->Yefx en a ->evaluate(YbJJ,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(YeSB en z a rv(proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YeS9 in Ok;apply existsb_exists in Ok as(nm&In&Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_tx_encode_generic);destruct(Enc _ At)as(hp&fp&sp&Ar&Ord&Low).
destruct(Yci4 u t hp fp sp v Mu Ar Ord Body)as(next&_&_&_&Frame);exact(Frame a Low).
- lookup_merge_table_body Look(Yh guestFn_keccak256);destruct(Hash _ At)as(st&pad&frontier&out&n& (St&Pad&Ast&Apad&Bs&Bp) &Low&Out&Len&Disj&Fit).
rewrite<-(n2w_w2n n)in Len.
apply(Ybnf u t st pad out(w2n n)v(proj1 Mu)St Pad Out Len(w2n_lt n)Ast Apad ltac:(pose proof(w2n_lt a);lia)ltac:(pose proof(w2n_lt a);lia)Fit Body(Yjx a(memory u a))).
+unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
+reflexivity.
- lookup_merge_table_body Look(Yh guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End Qb1g.
Module Qb1h.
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
Import QT QJ QGu Qef.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QQ Qac QcB QaQ QU Qb1f Qb1g Qad.
Theorem Yefz {F}(s t:state 64 F)tx cid hp sender st pad frontier(a:word64)rv:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender -> (forall entry,reached YbJI s YbJJ entry ->Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->Ya entry(strlit "out64")(hp+n2w 1)%w ->Yefv entry a/\Yefw entry a/\Yefx entry a) ->evaluate(YbJI,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(Yefu s t tx cid hp sender st pad frontier rv(Yjx a(memory s a)) (proj1 M)Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc&Hash&Curve).
change(memory last a=memory s a);rewrite(Yefy entry last a v(path_mapped _ _ _ _ M At)Enc Hash Curve Body);exact Own.
Qed.
End Qb1h.
Module QYu.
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
Import QJ Qzn QaX QU QN QT QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGu QbX.
Definition Yeg0:exp 64:=match sender_body with Seq(panLang.Call _ _[_;e;_])_=>e|_=>Const(n2w 0)end.
Definition YDB:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id") [Var Local(strlit "tx");Yeg0;Var Local(strlit "sender")].
Definition Yeg1:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq YDB Yeg1.
Proof. reflexivity. Qed.
Lemma Yeg2(v c:panSem.v 64) (sender:word64)pc ls sh:lookup_code Yi(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->pc=YbJI/\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\ FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP Yi(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(YbJI,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(YfI v(eq_sym V))as[tx ->];destruct(YfI c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qdi.
Theorem Yeg3 {F}(s t:state 64 F)sender:code s=Yi ->Ya s(strlit "sender")sender ->evaluate(YDB,s)=(None,t) ->exists en last rv tx cid,reached YDB s YbJI en/\ evaluate(YbJI,en)=(Some(panSem.Return rv),last) /\ Ya en(strlit "tx")tx/\Ya en(strlit "chain_id")cid/\Ya en(strlit "out20")sender/\ globals en=globals s/\memory en=memory s/\memory t=memory last/\globals t=globals last.
Proof.
intros C Send E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(R:reached YDB s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");Yeg0;Var Local(strlit "sender")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s Yeg0)as[c|];[|discriminate];injection Args as<-.
rewrite C in Look;destruct(Yeg2 v c sender _ _ _ Look)as(-> &tx&cid&Tx&Id&Out).
exists(set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End QYu.
Module Qb1i.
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
Import QT QN QJ Qav Qac QQ Qar Qcc Qai Qdc QY QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qoe.
Definition Yeg4(p:prog 64):=match p with DecCall k _ f _(DecCall l _ g _ _)=>bool_decide(k=strlit "bound") &&bool_decide(f=strlit "tx_encode_bound") &&bool_decide(l=strlit "buf") &&bool_decide(g=strlit "alloc")|_=>false end.
Import QdC Qfm QdD Qeq QYu QGu Qb1g QgV ProtectedGlobal Qzn.
Example generic_encoder_outside_writers:forallb(YaD Yeg4 Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:YFd YDB=true.
Proof. vm_compute;reflexivity. Qed.
Import Qae Qad.
Theorem Yeg5 {F}(start s t pk:state 64 F)lower hp a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YDB,s)=(None,t) ->lower<=clock t ->Yn s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy ->reached YDB s YbJJ pk ->Yefv pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(reached_trans _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached QG.entry_call start YDB s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Call Here)as At.
pose proof(Yxt _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:YZ u).
{ eapply(Yld Yeg4 start u YbEY lower);try eassumption;try reflexivity;try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:YkB(YlB(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(Yqf Yeg4 YDB s u YbEY(w2n a+8)generic_encoder_outside_writers(proj1(path_mapped _ _ _ _ Map Recovery))sender_call_floor_check Floor Here eq_refl)as(next&Ptr&Bound).
destruct Arenas as(cap&fp&sp&Pointers&Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as<-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End Qb1i.
Module Qb1j.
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
Import QJ QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX QaY Qaf Qdk QcT QYu.
Definition Yeg6(p:prog 64):=match p with|Dec k One(Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") &&bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i") |_=>false end.
Definition Yeg7(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:YBi Yeg6 Ymx Yeg7/\Yeg6 hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yeg8(vs:list(panSem.v 64))pc ls sh:lookup_code Yi(strlit "keccak256")vs=Some(pc,(ls,sh)) ->exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[=_<- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(YfI n(eq_sym N))as[len ->];destruct(YfI out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem Yeg9 {F}(s u:state 64 F):code s=Yi ->reached YDB s hash_body u ->exists dst n,Ya u(strlit "out")dst/\Ya u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D&P) &Hit).
destruct(Ygm Yeg6 Ymx Yeg7 D P YDB s u hash_body C eq_refl eq_refl At Hit)as(p&v&Seen&_& [No|(f&args&ls&rt&Fn&_& (vs&A&Look&_) & ->)]);[discriminate|].
unfold Yeg7 in Fn;apply bool_decide_spec in Fn;subst f;rewrite(YN _ _ C _ _ Seen)in Look.
destruct(Yeg8 _ _ _ _ Look)as(n&out&N&O);exists out,n;exact(conj O N).
Qed.
End Qb1j.
Module Qb1k.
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
Import QG QJ Qav Qbs Qaf QN QT Qad Qax QU Qex Qgh Qak Qbt QGu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YegA {F} mark allow k sh f args b target(s dest:state 64 F):forallb(YaD mark allow)(functions guestAst)=true ->code s=Yi ->mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->reached(DecCall k sh f args b)s target dest ->exists pc ls rt v z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let bound:=set_var k v(set_locals(locals s)z)in child_run(DecCall k sh f args b)s b bound/\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Closed _ _ _ _ _ _ C E Safe)as X;pose proof(YaR mark allow Closed _ _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition YegB(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem YegC {F} mark target key size tail(s dest:state 64 F)hp:forallb(YaD mark YegB)(functions guestAst)=true ->mark(YbJH key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->mark target=true ->size<dimword 64 ->code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->reached(YbJH key size tail)s target dest ->exists u,reached(YbJH key size tail)s tail u/\reached tail u target dest/\ Ya u key hp/\w2n hp+size<=w2n(Yac hp(n2w size))<=w2n Yy.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(YegA _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)as(pc&ls&rt&val&z& (args&A&L&_) &Run&Edge&Tail).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK L)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
destruct(YegA _ _ _ _ _ _ _ _ _ _ Closed(C:code bound=Yi)Off2 eq_refl Hit Tail)as(pc2&ls2&rt2&v&mid& (vs&Args&Look&_) &Body&Edge2&After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(w&V&Arg& ->);injection V as<-.
destruct(Yd8(set_locals ls2(dec_clock bound))mid(n2w size)v C Arg Body)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qb1k.
Module Qb1l.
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
Import QG QJ Qav Qbs QaX QU QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGu QbX QaY Qaf Qbs Qav Qb1j Qb1k.
Definition YegD(f:funname):=existsb(fun k=>bool_decide(f=strlit k)) ["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(YaD Yeg6 YegD)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YegE:=Yh guestFn_signature_recovery_parameters.
Definition YegF:=match YbJM with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YegG(v c:panSem.v 64)(hp:word64)pc ls rt:lookup_code Yi(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->pc=YegE/\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP Yi(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(YegE,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem YegH {F}(en u:state 64 F)hp:code en=Yi ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->reached YbJJ en hash_body u ->exists entry,reached YbJJ en YegE entry/\reached YegE entry hash_body u/\ Ya entry(strlit "out_hash")hp/\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy.
Proof.
intros C Hp Top At.
destruct(YegC Yeg6 hash_body(strlit "h")32 YbJM en u hp ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s&Seen&Path&H&Fit).
pose proof(YN _ _ C _ _ Seen)as Cs.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters") [Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]YegF)s q t)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Tick)end.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as<-.
rewrite Cs in Look;destruct(YegG v c hp _ _ _ Look)as(-> &Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(YaR Yeg6 YegD nonhash_recovery_closed _ _ _ _(YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)) (eq_refl:excludes_site Yeg6 YegD YegF=true)Tail)as No;discriminate No.
Qed.
End Qb1l.
Module Qb1m.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qav Qbs QaX QbN QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX Qbs Qav QaN QY QbN.
Section Trace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=if stop p then true else if target p then false else if excludes_site target allow p then true else match p with|Seq a b=>trace_local a&&framed key a&&trace_local b|If _ a b=>trace_local a&&trace_local b|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k))&&trace_local b|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(YaD target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition YegI p s:=exists q u,stop q=true/\reached p s q u/\reached q u dst last/\FLOOKUP(locals u)key=Some value.
Lemma YegJ p s q u:child_run p s q u ->YegI q u ->YegI p s.
Proof. intros Edge(b&t&S&At&To&K);exists b,t;split;[exact S|split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma YegK p s:code s=Yi ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->YegI p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn[trace_local]in Check;lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex; [pose proof(YaR _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&u&Edge&Tail)];[rewrite Eq in T;congruence|];apply(YegJ _ _ _ _ Edge);pose proof(YfE _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y4u _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+apply IHp1;assumption.
+apply IHp2;try assumption;erewrite Ybg;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with|- YegI(if ?cond then _ else _)_=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Closed _ _ _ _ _ _ C E Safe)as X;pose proof(YaR _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+apply IHp;try assumption;change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y4u _ _ _ _ Diff);exact K.
Qed.
End Trace.
Section WordTrace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition YegL:=YegI stop key dst last(ValWord w).
Hypothesis Closed:forallb(YaD target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma YegM p s:code s=Yi ->trace_local target stop allow key p=true ->Ya s key w ->reached p s dst last ->YegL p s.
Proof. exact(YegK target stop allow key dst last(ValWord w)Closed Hit p s). Qed.
End WordTrace.
End Qb1m.
Module Qb1n.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qbs QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX QaY Qbs.
Import list.
Lemma YegN {F}(s:state 64 F)args k(w:word64)vs:Ya s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma YegO(ps:list(varname*shape))(us:list(panSem.v 64))k sh v fm:List.length ps=List.length us ->FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t]ps IH];intros[|u us]fm E;try discriminate E.
- change(FLOOKUP(fm|+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us(fm|+ (n,u)));cbn in E;lia.
Qed.
Definition YegP(discard:bool)f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma YegQ {F}(s dest:state 64 F)discard f args key(w:word64)target ps k body rt:code s=Yi ->Ya s key w ->List.length ps=List.length args ->FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->YegP discard f(args++[Var Local key])<>target ->reached(YegP discard f(args++[Var Local key]))s target dest ->exists en,reached body en target dest/\Ya en k w/\code en=Yi.
Proof.
intros C K Len Fn Ne Path;destruct(Ya3 _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[contradiction|].
assert(Ent:exists ls rt',QJ.entry_call s f(args++[Var Local key])q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls&sh& (vs&Args&Look&_) & ->).
destruct(YegN s args key w vs K Args)as(us& -> &N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply YegO;lia|exact C]].
Qed.
End Qb1n.
Module Qb1o.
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
Import QJ Qav Qbs QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX QaY Qaf Qbs Qav Qb1j Qb1l Qb1m Qb1n.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition YegR:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition YegS k:=strlit(match k with|Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition YegT k:=Yh(match k with|Signpre155=>guestFn_signing_hash_pre155|Sign155=>guestFn_signing_hash_155|Sign2930=>guestFn_signing_hash_2930|Sign1559=>guestFn_signing_hash_1559|Sign4844=>guestFn_signing_hash_4844|Sign7702=>guestFn_signing_hash_7702 end).
Definition YegU k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition YegV k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition YegW k:=YegP true(YegS k)(YegU k++[local_arg "out_hash"]).
Definition YegX(p:prog 64)k:=match p with|panLang.Call(Some(None,None))f[Var Local x;Var Local o]=>match k with Sign155=>false|_=>bool_decide((f,x,o)=(YegS k,strlit "tx",strlit "out_hash"))end|panLang.Call(Some(None,None))f[Var Local x;Var Local c;Var Local o]=>match k with Sign155=>bool_decide((f,x,c,o)=(YegS k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end|_=>false end.
Definition YegY(p:prog 64):=existsb(YegX p)YegR.
Definition YegZ:=Yh guestFn_tx_signing_hash_mode.
Definition Yega k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition Yegb:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition YdPK:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition Yegc:=YegP true(strlit "keccak256")(YdPK++[local_arg "out"]).
Definition Yegd(p:prog 64):=match p with|panLang.Call(Some(None,None))f[RField i(Var Local x);RField j(Var Local y);Var Local o]=>bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out")) |_=>false end.
Example signing_argument_routes:trace_local Yeg6 YegY YegD(strlit "out_hash")YegE=true/\ trace_local Yeg6 Yegd YegD(strlit "out")YegZ=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yege p:YegY p=true ->exists k,p=YegW k.
Proof.
unfold YegY;intros Found;apply existsb_exists in Found as(k&_&Found);exists k.
destruct k;unfold YegX in Found;repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma Yegf p:Yegd p=true ->p=Yegc.
Proof.
unfold Yegd;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition Yegg(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma Yegh {F}(en u:state 64 F):code en=Yi ->reached hash_body en hash_body u ->u=en.
Proof.
intros C At;destruct(Ya3 _ _ _ _ At)as[(_& <-)|(q&t&Edge&Tail)];[reflexivity|].
set(rest:=match hash_body with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(YaR Yeg6 Yegg ltac:(vm_compute;reflexivity)rest _ hash_body u(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as No;discriminate No.
Qed.
Theorem Yegi {F}(en u:state 64 F)hp:code en=Yi ->Ya en(strlit "out_hash")hp ->reached YegE en hash_body u ->Ya u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants&Hash).
destruct(YegM _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:Yeg6 hash_body=true)_ _ C Variants Out At)as(p&caller&Choice&Site&To&Bound);destruct(Yege p Choice)as(k& ->).
pose proof(YN _ _ C _ _ Site)as C1.
destruct(YegQ caller u true(YegS k)(YegU k)(strlit "out_hash")hp hash_body(YegV k)(strlit "out")(YegT k)One C1 Bound ltac:(destruct k;reflexivity)ltac:(destruct k;vm_compute;reflexivity)ltac:(discriminate)To)as(wrapper&W&H&Cw).
assert(Route:YegT k=YegP false(strlit "tx_signing_hash_mode")(Yega k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(YegQ wrapper u false(strlit "tx_signing_hash_mode")(Yega k)(strlit "out")hp hash_body Yegb(strlit "out")YegZ One Cw H eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)W)as(mode&R&O&Cm).
destruct(YegM _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:Yeg6 hash_body=true)_ _ Cm Hash O R)as(q&call&Mark&Where&Go&V).
apply Yegf in Mark;subst q.
destruct(YegQ call u true(strlit "keccak256")YdPK(strlit "out")hp hash_body[(strlit "p",One);(strlit "n",One)](strlit "out")hash_body One(YN _ _ Cm _ _ Where)V eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)Go)as(entry&E&Dst&Ce).
rewrite(Yegh entry u Ce E);exact Dst.
Qed.
End Qb1o.
Module Qb1p.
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
Import QG QJ Qav QQ Qan QcB Qzn QKk QaX QU QN QT Qad Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX Qb1e Qb1g QYu QY QGu.
Import Qb1i ProtectedGlobal.
Import Qb1o Qb1l Qb1j Qaf QdC QdD Qeq Qdc Qav.
Definition Yegj(p:prog 64):=match p with DecCall _ _ f[] (DecCall k _ g _ _)=>bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(YaD Yegj Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QaY Qae Qad.
Theorem Yegk {F}(start s pk:state 64 F)hp a:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n YG<=w2n a ->reached YDB s YbJJ pk ->Yefw pk a.
Proof.
intros Map Base Seen Heap(Below&Limit)Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(reached_trans _ _ _ _ _ _ Public At)as Here.
destruct(Yeg9 s u Code Here)as(dst&n&Dst&Len).
assert(Floor:YkB(YlB(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(Yqf Yegj YDB s pk YbJJ(w2n a+8)public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf&Buf&Gap&Fit).
pose proof(YN _ _ Code _ _ Public)as Cp.
destruct(YegH pk u buf Cp Buf Fit At)as(entry&From&To&Out&Size).
pose proof(Yegi entry u buf(YN _ _ Cp _ _ From)Out To)as Same.
unfold Ya in Dst,Same;rewrite Dst in Same;injection Same as<-.
assert(Layout:Yb5 u YcZ YcY YG).
{ destruct(YeX _ _ _ _ start s recovery_sender_route(proj1 Map)Seen)as(alloc&Visit&p&ready& [= <-] &Edge&_& <-).
eapply(Yefo start alloc u hash_body Map Base Visit);eapply reached_trans;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists YcZ,YcY,YG,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(Yac dst(n2w 32)));lia.
Qed.
End Qb1p.
Module Qb1q.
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
Import QG QJ Qav Qaf QN QT Qad Qax QU Qbt QbN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qahj QaX Qaz1 QdC Qeq QdD Qfm Qdc QG.
Theorem Yegl {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F)low:let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->branch_slot_route key ds tail=true ->alloc_mark site=true ->forallb(YaD alloc_mark Qdc.writer_family)(functions guestAst)=true ->YFd root=true ->size<dimword 64 ->code start=Yi ->reached QG.entry_call start root initial ->YkB(YlB low)initial ->reached root initial goal last ->exists b,Ya last key b/\low<=w2n b/\w2n b+size<=w2n Yy.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(YdXx _ _ _ _ _ _ _ _ U Safe C Begin At)as(s&Seen&q&u&D&E&Tail).
change(Some tail=Some q)in D;injection D as<-.
pose proof(YN _ _ C _ _ Begin)as Ci;pose proof(YN _ _ Ci _ _ Seen)as Cs.
destruct(Yqf alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b&Hp&Low&High).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc&ls&rt&val&t& (vs&Args&Look&_) &Run&En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
rewrite Cs in Look;destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(w&V&Arg& ->);injection V as<-.
destruct(Yd8(set_locals ls(dec_clock s))t(n2w size)val Cs Arg Run)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold Ya;rewrite(YeSs _ _ _ _ _ _ _(proj2 U)Slot(YfE _ _ _ _ Cs E)Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qb1q.
Module Qb1r.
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
Import QG QJ Qav QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qahj QaX Qaz1 Qeq QdD Qdc QG Qb1q QYu QJW Qdh QJ7 QaKs.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition Yegm(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition Yegn(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition Yego(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition Yegp(k:point_use):=match k with normalize_sum=>Yh guestFn_ec_mul2|_=>Y7m end.
Definition Yegq k:=match find_binding(Yegm k)(Yegp k)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yegr k(p:prog 64):=match p with|panLang.Call _ f(Var Local x::_)|DecCall _ _ f(Var Local x::_)_=>bool_decide(f=Yego k/\x=Yegm k)|_=>false end.
Definition Yegs k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=Yegm k)|_=>false end.
Definition Yegt k:=List.hd[](lexical_paths(Yegr k)(Yegq k)).
Definition Yegu k:=lexical_at(Yegt k)(Yegq k).
Example point_use_routes k:unique_route(binding_tail::Yegt k)(Yegr k)(DecCall(Yegm k)One(strlit "alloc")[Const(n2w 96)](Yegq k))(Yegu k) /\ route_root_checks(binding_tail::Yegt k)(Yegr k)YDB=true/\ branch_slot_route(Yegm k)(Yegt k)(Yegq k)=true/\ forallb(YaD(Yegs k)Qdc.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem Yegv {F} k(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YDB s ->YkB(YlB low)s ->reached YDB s(Yegu k)u ->exists b,Ya u(Yegm k)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U&Safe&Slot&Closed).
eapply(Yegl YDB(Yegt k)(Yegr k)(Yegs k)(Yegm k)96(Yegq k)(Yegu k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End Qb1r.
Module Qb1s.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qeq QdD Qdc QG QYu QcT Qaq QaW QEw QJ7 Qb1r.
Import list.
Lemma Yegw(names:list varname)(args:list(panSem.v 64))tab k:forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab|++ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros[|v vs]tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab|+ (x,v)) |++ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma Yegx {F}(s:state 64 F)f arg rest k(b:word64)ps sh body rt pc ls r:code s=Yi ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->FLOOKUP Yi f=Some((k,sh)::ps,(body,rt)) ->QJ.entry_call s f(arg::rest)pc ls r ->Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D(vs&A&L&_);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as<-|discriminate].
rewrite C in L;destruct(Ycrk _ _ _ _ D _ _ _ _ L)as(_& ->);unfold Ya.
change(FLOOKUP((FEMPTY|+ (k,ValWord b)) |++ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite Yegw by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition point_body wide:=if wide:bool then Yh guestFn_ec_mul2 else Yh guestFn_ec_to_affine.
Definition Yegy wide:=strlit(if wide:bool then "out" else "pt").
Definition Yegz wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition Yeh0 wide(p:prog 64):=if wide:bool then match p with|Seq(panLang.Call _ f[Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end else match p with Dec k _(panLang.Load _(Op asm.Add[Var Local n;Const w]))(DecCall d _ g _(Seq _(DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64/\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition Yeh1 wide(p:prog 64):=Yeh0 wide p.
Definition Yeh2 wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Yegz wide)|_=>false end.
Example point_body_origins wide:forallb(Yrq(Yeh1 wide)(fun f=>bool_decide(f=Yegz wide)))(functions guestAst)=true/\ forallb(YaD(Yiw(Yeh1 wide)(fun _=>false))(fun _=>true))(functions guestAst)=true/\ Ye1(Yeh2 wide)YDB=(if wide then[Yegu multiply_out]else[Yegu normalize_sum;Yegu normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]); (strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma Yeh3 {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(Yegm k)b ->YJ(Yegu k)(Yego k)args ->QJ.entry_call s(Yego k)args(point_body(match k with multiply_out=>true|_=>false end))ls rt ->Ya(set_locals ls(dec_clock s))(Yegn k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_<-].
- eapply(Yegx s(strlit "ec_mul2")(Var Local(strlit "pq"))_ _ _ multiparameters One(Yh guestFn_ec_mul2)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(Yegx s(strlit "ec_to_affine")(Var Local(strlit "pq"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(Yegx s(strlit "ec_to_affine")(Var Local(strlit "sum"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem Yeh4 {F}wide(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YDB s ->YkB(YlB low)s ->reached YDB s(point_body wide)u ->exists b,Ya u(Yegy wide)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D&Parents&Sites).
destruct(Ygm(Yeh1 wide)(fun _=>false)(fun f=>bool_decide(f=Yegz wide))D Parents YDB s u(point_body wide)Cs ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:Yeh2 wide p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];cbn[Yeh2];apply bool_decide_spec;reflexivity. }
pose proof(Yc7 _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(Yegu ?k)_=>destruct(Yegv k start s st low C Root Floor Site)as(b&Hb&L&H);exists b;split;[exact(Yeh3 k st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End Qb1s.
Module Qb1t.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qeq QdD Qdc QG Qb1q QYu QJW QcT Qaq QaW QEw Qdh.
Definition Yeh5:=match find_binding(strlit "okr")Y7m with Some b=>b|None=>Skip end.
Definition Yeh6(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition Yeh7(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition Yeh8(p:prog 64):=match p with Dec k _(Var Local x)_=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition Yeh9(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:unique_route[binding_tail]Yeh6(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]Yeh5)Yeh5/\ forallb(YaD Yeh7 Qdc.writer_family)(functions guestAst)=true/\ forallb(Yrq Yeh8 Yeh9)(functions guestAst)=true/\ forallb(YaD(Yiw Yeh8(fun _=>false))(fun _=>true))(functions guestAst)=true/\ Ye1 Yeh6 YDB=[Yeh5].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YehA(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>Yeh9 f|_=>false end.
Example all_decompress_callers:Ye1 YehA YDB=[Yeh5].
Proof. vm_compute;reflexivity. Qed.
Lemma YehB {F}(s:state 64 F)args ls rt b:code s=Yi ->Ya s(strlit "pr")b ->YJ Yeh5(strlit "secp256k1_decompress_r")args ->QJ.entry_call s(strlit "secp256k1_decompress_r")args(Yh guestFn_secp256k1_decompress_r)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call(vs&Args&Look&_).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_<-];cbn[OPT_MMAP eval]in Args;unfold Ya in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Yh guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(Ycrk _ _ _ _ D _ _ _ _ Look)as(_& ->);reflexivity.
Qed.
Theorem YehC {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YDB s ->YkB(YlB low)s ->reached YDB s(Yh guestFn_secp256k1_decompress_r)u ->exists b,Ya u(strlit "out")b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U&Written&Decl&Parents&_).
destruct(Ygm Yeh8(fun _=>false)Yeh9 Decl Parents YDB s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YehA p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc7 _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(Yegl YDB[]Yeh6 Yeh7(strlit "pr")96 Yeh5 Yeh5 start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b&Hb&L&H).
exists b;split;[exact(YehB st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.
End Qb1t.
Module Qb1u.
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
Import QJ Qav QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qef Qb1s Qqf Qdc Qav.
Example multiplication_entry_observed:forallb(YaD(Yeh1 true)Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb1u.
Module Qb1v.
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
Import QG QJ Qav Qaf QN QT Qad QU QGu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qahj QaX Qaz1 Qeq QdD Qdc QG Qb1q QYu QJW Qdh QJ7 QaKs Qqf.
Inductive emission_link:=Y4q|public_curve|emit_x|emit_y.
Definition YehD k:=match k with Y4q=>YbJI|public_curve=>YbJJ|_=>Y7m end.
Definition YehE k:=match k with Y4q=>match find_binding(strlit "pk")YbJI with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>YehD k end.
Definition source_slot k:=strlit(match k with Y4q=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition YehF k:=strlit(match k with Y4q=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition YehG k(p:prog 64):=match k,p with|Y4q,panLang.Call _ f[Var Local tx;Var Local cid;_]=>bool_decide(f=YehF k/\tx=strlit "tx" /\cid=strlit "chain_id") |public_curve,DecCall _ _ f[_;_;_;_;Var Local o]_=>bool_decide(f=YehF k/\o=strlit "out64") |emit_x,panLang.Call _ f[Var Local x;_]|emit_y,panLang.Call _ f[Var Local x;_]=>bool_decide(f=YehF k/\x=strlit(match k with emit_y=>"qy"|_=>"qx" end)) |_,_=>false end.
Definition YehH k:=List.hd[](lexical_paths(YehG k)(YehE k)).
Definition YehI k:=lexical_at(YehH k)(YehE k).
Definition YehJ(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:unique_route(binding_tail::YehH Y4q)(YehG Y4q) (DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](YehE Y4q))(YehI Y4q) /\ route_root_checks(binding_tail::YehH Y4q)(YehG Y4q)YDB=true/\ branch_slot_route(strlit "pk")(YehH Y4q)(YehE Y4q)=true/\ forallb(YaD YehJ Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:unique_route(YehH k)(YehG k)(YehE k)(YehI k) /\ route_root_checks(YehH k)(YehG k)YDB=true/\branch_slot_route(source_slot k)(YehH k)(YehE k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YehK {F}(start s t:state 64 F)low:code start=Yi ->reached QG.entry_call start YDB s ->YkB(YlB low)s ->reached YDB s(YehI Y4q)t ->exists b,Ya t(strlit "pk")b/\low<=w2n b/\w2n b+72<=w2n Yy.
Proof.
intros C R H P;destruct key_buffer_routes as(U&S&K&Cl).
exact(Yegl YDB _ _ _(strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity)eq_refl C R H P).
Qed.
Theorem YehL {F} k(start s t:state 64 F):code start=Yi ->reached QG.entry_call start YDB s ->reached YDB s(YehI k)t ->exists en,reached YDB s(YehE k)en/\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U&Safe&Slot).
destruct(YdXx _ _ _ _ _ _ _ _ U Safe C R P)as(en&From&Way);exists en;split;[exact From|].
exact(YeSs _ _ _ _ _ _ _ U Slot(YN _ _(YN _ _ C _ _ R)_ _ From)Way).
Qed.
End Qb1v.
Module Qb1w.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QG QT QN QU QEw Qb1n.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Lemma YehM {F}(s:state 64 F)args e(w:word64)vs:eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma YehN {F}(s:state 64 F)f args e(b:word64)ps k body rt pc ls sh:code s=Yi ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->QJ.entry_call s f(args++[e])pc ls sh ->Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D(vs&A&Look&_);destruct(YehM s args e b vs V A)as(us& -> &N).
rewrite C in Look;destruct(Ycrk _ _ _ _ D _ _ _ _ Look)as(_& ->);apply YegO;lia.
Qed.
End Qb1w.
Module Qb1x.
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
Import QG QJ QN QT QU QGu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qdc QG QJW Qaq QJ7 Qb1v Qb1w Qqf.
Definition YehO k:=match YehI k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[]end.
Definition YehP k:=List.removelast(YehO k).
Definition YehQ k:=match k with Y4q=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with Y4q|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(YehQ k))]|_=>Var Local(source_slot k)end.
Definition YehR k(b:word64):=match k with Y4q|emit_y=>(b+n2w(YehQ k))%w|_=>b end.
Definition YehS k:=match k with Y4q=>YbJJ|public_curve=>Y7m|_=>YdNl end.
Definition YehT k:=strlit(match k with Y4q=>"out64"|_=>"out" end).
Definition YehU k:=let word4:=Comb[One;One;One;One]in match k with Y4q=>[(strlit "tx",One);(strlit "chain_id",One)] |public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)] |_=>[(strlit "a",word4)]end.
Example link_dispatch k:YehO k=YehP k++[link_value k] /\List.length(YehU k)=List.length(YehP k) /\ FLOOKUP Yi(YehF k)=Some(YehU k++[(YehT k,One)],(YehS k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma YehV {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(source_slot k)b ->YJ(YehI k)(YehF k)args ->QJ.entry_call s(YehF k)args(YehS k)ls rt ->Ya(set_locals ls(dec_clock s))(YehT k)(YehR k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A&L&Fn).
assert(Args:YehO k=args)by(destruct k;exact(proj2 Call)).
rewrite<-Args,A in Ent;refine(YehN s(YehF k)(YehP k)(link_value k)_(YehU k)_ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value YehR YehQ eval OPT_MMAP];unfold Ya in H;rewrite H;reflexivity.
Qed.
End Qb1x.
Module Qb1y.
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
Import QG QJ Qav Qaf QN QT.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qdc QG QYu QJW QcT Qaq QaW QY QJ7 Qb1v Qb1x Qqf.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition YehW stage:=match stage with public_stage=>Y4q|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition YehX stage:=match stage with emitter_stage=>Y7m|_=>YDB end.
Definition YehY stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[YehW stage]end.
Definition YehZ stage(p:prog 64):=match stage,p with|public_stage,DecCall _ _ f[] (DecCall k _ g _(DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters") |curve_stage,DecCall k _ f _(Seq _(DecCall d _ g[_;panLang.RStruct(Const w::_)]_))=>bool_decide(w=n2w 13822214165235122497/\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt") |emitter_stage,Seq(If _(DecCall k _ f[RField i(Var Local x)]_)_)_=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3/\x=strlit "a") |_,_=>false end.
Definition Yeha stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k)) (match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition Yehb stage(p:prog 64):=match p with|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=YehF(YehW stage))&&negb(existsb(fun k=>YehG k p)(YehY stage)) |_=>false end.
Example stage_origins stage:let entry:=YehZ stage in let name:=YehF(YehW stage)in forallb(Yrq entry(fun f=>bool_decide(f=name)))(functions guestAst)=true/\ forallb(YaD(Yiw entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaD(Yehb stage)(Yeha stage))(functions guestAst)=true/\ excludes_site(Yehb stage)(Yeha stage)(YehX stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:Ye1(YehG k)QG.entry_call=[YehI k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem Yehc {F} stage(start r u:state 64 F):code start=Yi ->reached QG.entry_call start(YehX stage)r ->reached(YehX stage)r(YehS(YehW stage))u ->exists k t args ls rt,List.In k(YehY stage) /\reached(YehX stage)r(YehI k)t/\ YJ(YehI k)(YehF k)args/\QJ.entry_call t(YehF k)args(YehS k)ls rt/\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(YN _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D&Parents&Closed&Safe).
destruct(Ygm(YehZ stage)(fun _=>false)(fun f=>bool_decide(f=YehF(YehW stage)))D Parents(YehX stage)r u(YehS(YehW stage))Cr ltac:(destruct stage;reflexivity)ltac:(destruct stage;reflexivity)R ltac:(destruct stage;reflexivity))as(p&t&At&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(YaR _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>YehG k p)(YehY stage)=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];cbn[Yehb]in Good;assert(E:bool_decide(YehF(YehW stage)=YehF(YehW stage))=true)by(apply bool_decide_spec;reflexivity);rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k&K&Tag).
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Root At)Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[YehY YehW]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End Qb1y.
Module Qb1z.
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
Import QG QJ Qaf QN QT Qad QU QGu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qeq QdD Qdc QG QYu QJW QY QJ7 Qb1v Qqf Qb1x Qb1y Qaa.
Definition Yehd {F}(s:state 64 F)key low size:=exists b,Ya s key b/\low<=w2n b/\w2n b+size<=w2n Yy.
Lemma Yehe {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YDB s ->YkB(YlB low)s ->reached YDB s YbJJ u ->Yehd u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(Yehc public_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(YehK start s st low C Root Floor Site)as(b&Hb&Lo&Hi).
pose proof(YehV Y4q st args ls rt b(YN _ _(YN _ _ C _ _ Root)_ _ Site)Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite Yq by(pose proof(w2n_lt Yy);lia);lia].
Qed.
Lemma Yehf {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YDB s ->YkB(YlB low)s ->reached YDB s Y7m u ->Yehd u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(Yehc curve_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(YehL public_curve start s st C Root Site)as(pk&P&Same).
destruct(Yehe start s pk low C Root Floor P)as(b&Hb&Lo&Hi).
assert(H:Ya st(source_slot public_curve)b)by(unfold Ya;rewrite Same;exact Hb).
exists b;split;[exact(YehV public_curve st args ls rt b(YN _ _(YN _ _ C _ _ Root)_ _ Site)H Call Ent)|auto].
Qed.
Theorem Yehg {F}(start s en u:state 64 F)low:code start=Yi ->reached QG.entry_call start YDB s ->YkB(YlB low)s ->reached YDB s Y7m en ->reached Y7m en YdNl u ->Yehd u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
destruct(Yehc emitter_stage start en u C Full At)as(k&st&args&ls&rt&K&Site&Call&Ent& ->).
pose proof(reached_trans _ _ _ _ _ _ Curve Site)as Caller;destruct(YehL k start s st C Root Caller)as(orig&O&Same).
destruct K as[<-|[<-|[]]];destruct(Yehf start s orig low C Root Floor O)as(b&Hb&Lo&Hi).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(YehV emit_x st args ls rt b(YN _ _(YN _ _ C _ _ Full)_ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(YehV emit_y st args ls rt b(YN _ _(YN _ _ C _ _ Full)_ _ Site)H Call Ent)|rewrite Yq by(pose proof(w2n_lt Yy);lia);lia].
Qed.
End Qb1z.
Module Qb20.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT Qb1s QJW Qb1t QeI QdD Qeq Qb1u QQ Qef Qayx Qac Qb1g Qaf QJ QKH Qb1z QGu Qqf QY QYu Qb1i QG QdC Qae Qzn Qad.
Open Scope N_scope.
Theorem Yehh {F}(start s pk:state 64 F)hp a ws:mapped start ->reached QG.entry_call start sender_body s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n ws+640<=w2n a -> (forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yiu=Some(ValWord ws)) ->reached YDB s YbJJ pk ->Yefx pk a.
Proof.
intros Map Seen Heap(Below&Limit)Workspace Stable Public en t rv At Run.
assert(Call:reached QG.entry_call start YDB s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(YN _ _(proj1 Map)_ _ Call)as Code.
assert(Floor:YkB(YlB(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(reached_trans _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s Y7m en).
{ rewrite sender_call_layout;eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(reached_trans _ _ _ _ _ _ Seen From)as Full.
apply(YeSP en t a rv(path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YeTO start v z ws a res Map(reached_trans _ _ _ _ _ _ Full Site)(Stable _ _(reached_trans _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt Yy)as Fit.
split;[|split;[|split]];intros e E.
+destruct(YehC start s e(w2n a+8)(proj1 Map)Call Floor(reached_trans _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+pose proof(reached_trans _ _ _ _ _ _ Curve E)as Path.
destruct(Yeh4 true start s e(w2n a+8)(proj1 Map)Call Floor Path)as(dst&Out&Low&High).
destruct(Yqf(Yeh1 true)YDB s e mul2(w2n a+8)multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))as(cap&Ptr&Gap&Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+destruct(Yeh4 false start s e(w2n a+8)(proj1 Map)Call Floor(reached_trans _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+destruct(Yehg start s en e(w2n a+8)(proj1 Map)Call Floor Curve E)as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qb20.
Module Q63.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QeI Qan Qb1p QcB QQ Qac Qai Qb1g QJ QGu Qb20 QY Qb1e QYu Qb1i Qb1h QG Qae Qzn Qad.
Open Scope N_scope.
Theorem Yehi {F}(start s t:state 64 F)lower hp sender a ws:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YDB,s)=(None,t) ->lower<=clock t ->Ya s(strlit "sender")sender ->Yn s hp ->w2n sender+20<=w2n hp<=w2n Yy ->w2n YG<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a -> (forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yiu=Some(ValWord ws)) ->Yn t hp/\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap(Room&Limit)Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(Yeg3 s t sender(proj1 Ms)Sender Run)as(en&last&rv&tx&cid&At&Body&Tx&Id&Out&EnterG&EnterM&ExitM&ExitG).
pose proof(Yefp start s Map Base Seen)as Layout.
assert(EnLayout:Yb5 en YcZ YcY YG).
{ unfold Yb5 in*;rewrite EnterG;exact Layout. }
assert(EnHeap:Yn en hp)by(unfold Yn;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n Yy)by lia.
assert(Regions:forall pk,reached YbJI en YbJJ pk ->Yefv pk a/\Yefw pk a/\Yefx pk a).
{ intros pk Visit.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Public.
split.
+exact(Yeg5 start s t pk lower hp a Map Base Releases Saved Seen Run Time Heap(proj1 Older)Limit Public).
+split.
*exact(Yegk start s pk hp a Map Base Seen Heap Older Above Public).
*exact(Yehh start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(Yefz en last tx cid hp sender _ _ _ a rv(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast&Cell).
split.
- unfold Yn;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Q63.
Module Q8Q.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qag QeI QaW Qa6 QcY Qbd Qdf Qaf QJ QKk QY QN QG Qzn.
Open Scope N_scope.
Local Example sender_after_state_init:forallb(cut_entry Yeg YeSk YP4)(functions guestAst)=true/\ YfA Yeg YeSk YP4 QG.entry_call=true/\ YfA Yeg YeSk YP4 sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yehj input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sender_body s ->exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs/\ forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yiu=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed&Scan&Target).
destruct(Yfu _ _ _ Closed _ _ _ _ Code Scan Target At)as(q&st&Marker&Visit&Tail).
pose proof(Yc7 Yeg _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcrO input ctxt s0 k st D Visit)as(bs&ws&Block&Workspace&Floor).
pose proof(YN _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ st _ s Ct(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(Yaf _ _ workspace_table_checked Yev st p v Ct eq_refl(reached_trans _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Q8Q.
Module Q64.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 Qw5 QeH QdO Qe2 Qgq QQ QN QJ Qae QbV QbO QaT Qat Qau Qas Qcx Qab Qad QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qld QeB Qauq QiL Qb5 Qkv.
Import QvB QoW Qa9.
Lemma Yehk {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:let builder:=BuilderKeyBuffer buf in mapped en ->Ya6 en bs pl rows n bo arr tx log builder ->YcW en hp directory segments records zones ->Ymp en hp bs pl rows n bo arr tx log builder segments records zones ->Yrl en bs pl rows n bo arr tx log builder buf segments records zones ->YxE directory records zones floor ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->YcW last top directory segments records zones/\ Ymp last top bs pl rows n bo arr tx log builder segments records zones/\ Yrl last bs pl rows n bo arr tx log builder buf segments records zones/\ forall b len,YeW en hp directory segments records zones b len ->forall a,YD b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0&_&_&H&_&_&BsTx&TxEnd&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,YeW en hp directory segments records zones b len ->forall a,YD b len a ->memory last a=memory en a).
{ intros b len Piece a[Lo Hi].
pose proof(Ywb en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(Yon en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(YqC en last hp top directory segments segments records zones Dir M Dom Byte Top(proj1 Span)(or_introl eq_refl) (Names _(or_intror(or_intror(or_introl eq_refl))))Pieces).
- split.
+refine(proj1(YeBz en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones Snap(Y7t _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
*split;[exact Dom|intros a Cell;unfold YD in Cell;apply Keep;lia].
*split;[exact Dom|intros a Cell;unfold YD in Cell;apply Keep;lia].
*intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready&Apart).
destruct(Ydw en hp r b len Ready Seg)as(Lo&End).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbE;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YD in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base&_);unfold sourceBase in Base;lia.
+split.
*exact(YeDM en last bs pl rows n bo arr tx log builder hp top buf segments records zones Group(proj1 Dir)Top A Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Keep(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ix).
*exact Pieces.
Qed.
Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:let builder:=BuilderKeyBuffer buf in mapped en ->Ya6 en bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions)Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(Yehk en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&_).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj(N.le_trans _ _ _ Bound(proj1 Span))Regions))))).
Qed.
Lemma Yehl {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:let builder:=BuilderKeyBuffer buf in mapped en ->Ya6 en bs pl rows n bo arr tx log builder ->YgU en bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs<=w2n arr+128 ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->YgU last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(Yehk en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index&Global&_&Low&Ready&_).
apply(YeDn en last h top directory seg seg rec zones ceiling index Dir Reads Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu en last h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Ydw en h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia.
Qed.
End Q64.
Module Q7J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QiZ Qf7 Qcc Qar Qai QG QJ QQ Qav Qae Qad.
Open Scope N_scope.
Local Opaque Yi.
Import Qzn.
Definition Yehm(p:prog 64):=match p with|DecCall k One f[Const w]_=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24) |_=>false end.
Local Example sender_alloc_closed:forallb(YaD Yehm Ynx)(functions guestAst)=true/\ forallb(YaD Yehm Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yehn {F}(start alloc:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YFm alloc ->lower<=clock alloc ->Yn alloc hp ->aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C&I).
assert(A:YZ alloc).
{ refine(Yld Yehm start alloc YFm lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
End Q7J.
Module QVw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qae QaT Qat Qau Qas Qcx Qab QU Qad Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QKy Q63 Q8Q Qzn QYu Qa4 ProtectedGlobal Qaw Q64 Qb5 QiI Qbk QcH QT.
Definition Yn0(extra:word 64->N->Prop) (key:word 64)b len:=extra b len \/(b=key/\ len=24).
Lemma Yeho extra key:aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(Yn0 extra key)key.
Proof.
intros Al Fit;split;[lia|intros a(j&J& ->);exists key,24;split;[right;auto|]].
unfold YD;rewrite(YoW key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)YDB=true/\ globals_check(Yag false)(preserves_key(Yag false)24)YDB=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example sender_globals:globals_check(strlit "bs")(preserves_key(strlit "bs")24)YDB=true/\ globals_check(strlit "ts")(preserves_key(strlit "ts")24)YDB=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YDB,s)=(None,t) ->lower<=clock t ->reached QG.entry_call start YFm alloc ->Yn alloc key ->Yn s hp ->Ya s(strlit "sender")key ->aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n Yy ->memory s=memory alloc ->globals s=globals alloc|+ (strlit "heap_ptr",ValWord hp) ->forall bs pl rows n bo arr tx log buf extra,w2n YG<=w2n bs ->YcQ bs pl rows n bo arr tx log buf extra alloc ->query_owned(Yn0 extra key)key/\ YcQ bs pl rows n bo arr tx log buf(Yn0 extra key)t/\ w2n bs+80<=w2n key/\ (forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\ forall cell directory floor,w2n bs<=floor ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead(Space&Limit)Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group&_).
pose proof Group as(h&old&fresh&Ptr&_&_&BsTx&TxKey&Bs&Ts&_).
unfold Yn in Ptr;rewrite Hkey in Ptr;injection Ptr as<-.
destruct(Yehj input ctxt s0 k s D At)as(bs' &ws&Name&Low&Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->Yn t hp/\memory t a=memory alloc a).
{ intros a L E;destruct(Yehi start s t lower hp key a ws M Base U P At Run Cut Sender Hptr ltac:(lia)ltac:(lia)E ltac:(lia)Stable)as(End&W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qbk.reached_byte_order _ _ _ _ At);symmetry;exact(Qbk.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name[<-|[<-|[<-|[<-|[]]]]];first[rewrite(globals_check_sound _ _(YbM _ 24)_(proj1 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbM _ 24)_(proj2 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbM _ 24)_(proj1 sender_directory_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbM _ 24)_(proj2 sender_directory_globals)s t None(proj1 Ms)Run)];rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ refine(Yd3c alloc t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)key hp Group Hkey End Ahead ltac:(lia)_ _ Dom Be(fun a L E=>proj2(Keep a L E))).
- exact(Names _(or_introl eq_refl)).
- exact(Names _(or_intror(or_introl eq_refl))). }
split;[exact(Yeho extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(Yefk alloc t bs pl rows n bo arr tx log buf extra(Yn0 extra key)key hp Layout Active Hkey End ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))_).
intros b len[Old|[-> ->]];[now left|right;change(w2n YG)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp(path_mapped _ _ _ _ M Before)Group Scan Below Hkey End Ahead ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))Names).
Qed.
End QVw.
Module Q8d.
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
Import QaM Qdx Qha Qagm Qnx Qbl Qa5 QhI QbX.
Local Abbreviation body:=(before_mark Yol(Ydv false)).
Import Qb1a.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma Yehp a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma Yehq k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->mark(DecCall k sh f args b)=false ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\ caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma Yehr a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b/\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Q8d.
Module QWA.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbN Qav QN QT QWx Qbs.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_binding_spine b|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f&&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya3 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfE _ _ _ _ C Edge)as Cu;cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaR mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply Yxi;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaR mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaR mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaR mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End QWA.
Module QZu.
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
Import Qav QAc QhI QaM Qdx Qak Qkx Qha QUB QbX Qagm QVc QEY Qdy Qa69 QWA.
Definition Yehs high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:forallb(YaD YRa YzD)(functions guestAst)=true/\ checked_binding_spine YRa YzD Yae=true/\ incoming_slot YRa(strlit "index")Yae=true/\ forall high,incoming_slot(YdTr(Yehs high))(strlit "index")Yb9=true.
Proof. repeat split;try(vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma Yeht {F} high(s u:state 64 F):code s=Yi ->reached Yb9 s(Store(YTl high)(YZd high))u ->FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=Yehs high).
assert(K:YdTq k(Store(YTl high)(YZd high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin&Closed&Check&_).
destruct(YdJv _ _ _ _ _ Origin C At K)as(p&x&Parent&Edge&Seen).
pose proof(YX0 _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(Yazv _ _ _ _ _ _ Way(proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn[YdTr]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End QZu.
Module Q4F.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QaW QHj QG QPJ QOn QnG.
Example receipt_allocation_unique_check:forallb(YaD YdW1 Y1Q)(functions guestAst)=true/\ Ye1(fun p=>negb(separated YdW1 Y1Q p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yehu {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start YuL s ->reached QG.entry_call start YuL t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed&Static).
exact(YdZd _ _ Closed QG.entry_call start YuL s t C Static eq_refl A B).
Qed.
End Q4F.
Module Q9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QnG QaX QbW QaP.
Open Scope N_scope.
Import QnE QbN Qagm QWA QnG QaXV.
Import extra.
Import Qb1a QbG Q4F QrS QtC.
Definition Yehv(high:bool):= [seq_second;seq_second;binding_tail]++(if high then[seq_second]else[]).
Definition Yehw(high:bool):=if high then Seq(Y20 true)YuZ else Yci7.
Example encoded_parent_checks:forall high,Yq5(YefQ high)(Yehw high) /\ unique_route(Yehv high)(YLk[seq_first](YefQ high))Yae(Yehw high) /\ slot_route(strlit "index")(Yehv high)Yae=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.
Theorem Yehx {F} high(start u pub:state 64 F)count:mapped start ->reached QG.entry_call start YuL pub ->Ya pub(strlit "ntx")count ->reached QG.entry_call start(Y20 high)u ->exists j,Ya u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent&Route&Slot).
assert(On:YefQ high(Y20 high)=true)by(destruct high;reflexivity).
destruct(YkM _ _ _ _ _ Parent(proj1 M)At On)as(x&Seen&Edge).
destruct(YeX _ _ _ _ start x Route(proj1 M)Seen)as(en&Entry&Path).
pose proof(YnB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(YcpW start en M Entry)as(init&head&j&ls&rv&last&Visit&Past&Guard&Id&Cap&Rest).
destruct(Ycpa start init M Visit)as(pub2&Pub2&_&Same).
pose proof(Yehu start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold Ya;rewrite Keep;exact Id|].
apply(YcpZ start init head j count M Visit Past);[unfold Ya;rewrite Same;exact Count|exact Guard].
Qed.
End Q9e.
Module Q8Z.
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
Import QaM Qdx Qha Qagm Qnx Qbl Qa5 QhI QbX.
Local Abbreviation body:=(before_mark Yol(Ydv false)).
Import Qb1a Qmm Q8d.
Lemma Yehy {F}(m enc:state 64 F):evaluate(YbEP,m)=(None,enc) ->memory enc=memory m/\ forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold YbEP in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as<-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Q8Z.
Module QS2.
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
Import QaM.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=if early p then Some p else if late p then None else match p with|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma Yehz p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn[first_before];rewrite H;reflexivity. Qed.
Theorem YxQ {F} target(last:state 64 F)p s q:caller_path late target last p s ->first_before p=Some q ->exists u,caller_path early q u p s/\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn[first_before];intro Found.
- rewrite(Yehz target H)in Found;destruct(early target)eqn:Hit.
+injection Found as<-;eexists;split;apply at_mark;assumption.
+discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(mid&Left&Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply Yxi;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(st&Left&Right);exists st;split;[eapply Yxi;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(st&Left&Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import QJ.
Lemma YSE {F} mark target(u s:state 64 F)key sh f args tail:mark(DecCall key sh f args tail)=false ->caller_path mark target u(DecCall key sh f args tail)s ->exists pc ls rt val z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let bound:=set_var key val(set_locals(locals s)z)in child_run(DecCall key sh f args tail)s tail bound/\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End QS2.
Module Qb21.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qab QN QT Qad.
Open Scope N_scope.
Import Qh5.
Import QbV Qa9 Qat QaT Qbi Qbm Q3p QcC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qaz QI4 QgT Qbi QcC.
Lemma Yei0 {F}(s:state 64 F)hp bs pl rows n bo arr dst:sourceBase<=w2n bs ->YsL s bs ->w2n(YE bs)<=w2n dst ->YefR s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start&End&Records)Bound log buf items Group Rows q In b len Seg[Lo Hi].
destruct(YcmC s bs(YE bs)(block_rows++[YaL])(Yac bs(n2w 80))ltac:(lia)YcmA Records)as(initial&Bind&Ordered).
assert(Eq:items=initial).
{ apply(Yv9 s hp(YE bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(YcmE s _ _ _ item Ordered Member)as(stop&_&Max&Ready).
exact(Ycm2 s stop _ item Ready Max). }
subst items;destruct(YcmE s _ _ _ q Ordered In)as(stop&_&Max&Ready).
destruct(Ydw s stop q b len Ready Seg);lia.
Qed.
End Qb21.
Module QhN.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat Qek QoC QmI Qa9 Qau QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QDG Qbi QbV Qbm Qaz QbX.
Import Parameters.
Definition Yds(bo req:word 64):=w2n req+128-w2n bo.
Definition YOr owns(bo req b:word 64)(bytes:N):Prop:=owns b bytes \/(b=bo/\bytes=Yds bo req).
Definition Yei1(bo req:word 64)(items:list table_instance):=forall q,List.In q items ->forall b bytes,YV q b bytes ->YU bo(Yds bo req)b bytes.
Lemma Yei2 {F}(s:state 64 F)hp owns items bo req:Yeq s hp owns items ->Yei1 bo req items ->Yeq s hp(YOr owns bo req)items.
Proof.
intros(G&Peers)Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R&Apart);split;[exact R|].
intros base len b n[Old|[-> ->]]Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.
Import QaT Qp9.
Lemma Yei3 {F}(s:state 64 F)lo hi items bo req:ordered_instances s lo hi items ->w2n hi<=w2n bo \/ (w2n bo<=w2n req/\w2n req+128<=w2n lo) ->Yei1 bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(YcmE s hi items lo q Ordered In)as(stop&Min&Max&Ready).
destruct(Ydw s stop q b len Ready Seg).
unfold YU,Yds;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.
Lemma Yei4 bo req old fresh:Yei1 bo req old ->Yei1 bo req fresh ->Yei1 bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End QhN.
Module QUt.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qc2 QbO Qa0 Qbi Qdq QaT Qbm QJ Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QGd QhN.
Definition YIZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->Yei1 bo arr(old++fresh).
End QUt.
Module Q9f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QeH QdO Qe2 QQ QN QJ Qae Qbi QbE QcC Qdq QbO Qa0 QaT Qc2 Qbm QdY Qat Qau Qas Qcx Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qld.
Import QUt QhN Qp9 Qa9.
Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YIZ s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ YIZ t bs pl rows n bo arr tx log builder/\ forall extra,YcQ bs pl rows n bo arr tx log buf extra s ->YcQ bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:Yn t hp)by(unfold Yn;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Gr':Yeq t hp owns(old++fresh)).
{ apply(YyO s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a I Seg[Lo End];pose proof(Sep r I b len Seg).
unfold YU,Yds in*;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(YaU t bs)(block_rows++[YaL])os ->List.Forall2(YaU t tx)tx_rows fs ->Yeq t top owns(os++fs) ->old=os/\fresh=fs).
{ intros top os fs B T G;exact(Yrs t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:Ya6 t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra(_&Size&Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold Yn in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh(proj1 Dir)Bl Tr Gr). }
exists hp,parts,records,zones;split.
+refine(YqC s t hp hp directory parts parts records zones Dir M Dom Byte Top(N.le_refl _)(or_introl eq_refl)ltac:(rewrite Gl;reflexivity)_).
intros b len Piece a[Lo End];pose proof(Ywb s hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);apply Keep;lia.
+split.
*destruct Snap as(os&fs&B&T&G&OldSep).
destruct(Yrs s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
*split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold Yn in H;rewrite Top in H;injection H as<-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Ygu s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte _).
intros b len a Seg[Lo End];pose proof(YuG s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Q9f.
Module Q9I.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 QQ QG QN QJ QY QaT Qat Qas Qcx Qaa QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT.
Import QtC Q8d QaM ProtectedGlobal Qak QFu.
Import Q9f QUU Q9e Q7O QrS QUt QyP QnG QkC.
Local Abbreviation mark:=(YfK "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yci7 st ->caller_path mark YFm alloc Yci7 st ->reached QG.entry_call start YuL pub ->Ya pub(strlit "ntx")count ->w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->Yl st bo 24=Word txs ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->YIZ st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ya6 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor/\ (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\ forall extra,YcQ bs pl rows n bo arr tx log buf extra st ->YcQ bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change Yci7 with(Seq(Y20 false)(Seq(Y20 true)YuZ))in Path.
destruct(Yehp _ _ _ _ _ _ Path eq_refl)as(mid&First&Rest).
destruct(Yehp _ _ _ _ _ _ Rest eq_refl)as(v&Second&Tail).
assert(Root:reached QG.entry_call start(Y20 false)st)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yehx false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeSi start st M B At))as(bytes&len&Enc).
assert(L:w2n(YmG txs(n2w j))=w2n txs+j*16)by(rewrite(proj1(YAm txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(H:w2n(YmG txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))by(rewrite(proj2(YAm txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>YmG txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(YciC st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv&Dv&Bv&Keep).
assert(AtV:reached QG.entry_call start YuZ v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(YdNa _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ AtA),<-(Qbk.reached_byte_order _ _ _ _ AtV);exact Bv)Frame)as(Ga&Ca&_&Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Q9I.
Module Q9J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 Qai QQ QG QN QJ Qae QaT Qat Qas Qcx Qab Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QKy Qzn QT.
Import Q7C QtC Q8Z Q8d QS2 QaM Qmm Qnx Qar Qb5 QxE ProtectedGlobal Qa4 Qak QFu.
Local Abbreviation body:=(Ydv false).
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation encoder:=(Yh guestFn_encode_transaction).
Definition Yei5:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)Yei5=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body m ->lower<=clock m ->caller_path mark YFm alloc body m ->exists st,caller_path mark YFm alloc Yci7 st/\ reached QG.entry_call start Yci7 st/\ mapped st/\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\ forall hp,Yn m hp -> (forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\ forall bs pl rows n bo arr tx log buf cell directory floor,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->Ya6 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor/\ forall extra,YcQ bs pl rows n bo arr tx log buf extra m ->YcQ bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq YbEP Y94)in Path.
destruct(Yehp _ _ _ _ _ _ Path eq_refl)as(enc&Index&Tail).
change Y94 with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction") [Var Local(strlit "tx")]Yci7)in Tail.
destruct(YSE mark YFm alloc enc(strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")]Yci7 eq_refl Tail)as(pc&ls&rt&v&last&Enter&Run&Edge&Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(YI _ _ _ _ Index Mm)as Me.
destruct Enter as(vs&Args&Look&Tick);rewrite(Yal _ _ _ _ _ _ _ _ _(proj1 Me)encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key Yei5 ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(YbU key _(YbM key 24)encoder(All key In) (set_locals ls(dec_clock enc))last _(proj1 Me)Run).
apply(proj2(Yehy m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YI _ _ _ _ Run Me)|split;[apply Names;cbn[Yei5 List.In];tauto|]].
intros hp Hp.
destruct(YeYd start m lower M B U P At Cut)as(h&fp&sp&Ap&O).
pose proof(proj1 Ap)as H;unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(Yehy m enc Index)as(Mem&Gl).
assert(Ae:YaH enc hp fp sp).
{ destruct Ap as(A&Fp&Sp);unfold YaH;rewrite !Gl by discriminate;auto. }
destruct(Yci6(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top&Post&Ord&Grow&Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Index)as(Di&_&Bi&_).
pose proof Ord as(_&Limit&_&_&_&Al&_).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp(proj1 Post)Al(conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)ltac:(intros key In;apply Names;cbn[Yei5 List.In]in*;tauto))as(Gt&Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(Y3N m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp(proj1 Post)Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Q9J.
Module Qb22.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qb8 QaiF QJ QN QT Qab Qai Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP QaoY Qd4 Qc1 QaoW.
Theorem Yei6 input ctxt s0 k b sys lower ws bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n ws/\ w2n ws+8<=w2n bs/\ exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) /\ w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(YdtH input ctxt s0 k sys lower D Sys Cut U P)as(first&hp&owner&lo&hi&base&row&Site&_&_&Layout&Order).
pose proof(YeT start b first(evaluate_decls_functions _ guestAst s0 D)B Site)as<-.
destruct Layout as(_&_&Front&Earlier&_&W&Registered&G&_).
rewrite Ws in W;injection W as<-. rewrite Bs in G;injection G as<-.
destruct Registered as(_&_&_&Scratch&_).
split;[lia|split;[exact(proj1 Order)|]].
destruct(YdtE input ctxt s0 k sys lower D Sys Cut U P)as(b0&hp0&ws0&bs0&bo&item&Site0&Path&H&Limit&Bs0&Older&Work&Cache&Rest).
destruct Work as(_&_&_&nib&Nib&_).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End Qb22.
Module Qb23.
Import Base Classical.
Import words.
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
Import QaXJ QcN Qan Qae Qad QfN Qii QaXL Qaa Qafd QaVK QaVL.
Theorem Yei7 input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->exists hdr si pl arr n,Yn h hdr/\w2n hdr<=w2n Yy/\YcO h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\ (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoT h arr hdr n/\QaVK.YciR h arr n pl/\ w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr/\YyM start hdr(pl+n2w 32)%w/\w2n YG<=w2n si/\YyM start hdr si/\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcU8 input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycoc input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) & (Size&arr&n&Arr&Num&Bound&Order&Fits& [Raw Ranges]) &Witness).
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(YqT st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|split].
+apply(Ycom st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+split;[unfold QaVK.YciR;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
*right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
*split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia|exact Order]].
Qed.
End Qb23.
Module Qb24.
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
Import QaX QG Qae Qad.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QcN Qep Qan Qai QhI QaM Qii QfN QaZ8 QaZH QaVK Qhu.
Theorem Yei8 input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->YciR en arr n pl ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->YciR fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yq;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=Ynm arr j)by(unfold Ynm,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor&O).
assert(Ord:YyM start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(Ycx4 input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V(conj P(eq_ind_r(fun a=>memory en a=Word len)L Len))ltac:(lia)ltac:(lia)Ord Prior Saved Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qb24.
Module Qb25.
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
Import QN QT QU Qaa QaM QJ QQ QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI QZ Qaf Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR Qah Qbs QaZ QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVL QaVS Qbd QaVx QaW1 QaW0 QaWJ QaWK QaWL Qa6 QaNS QaWd QaXJ QaZ2 QaVK Qafd QaZI.
Theorem Yei9 input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl bs,Ya u(strlit "si")si/\memory u si=Word pl/\Ya u(strlit "pl")pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\YaJ(w2n bs)(globals u) /\YMY u pl bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YclD input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
destruct(Yclu db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycwb z u _ Mz Fz Rz)as(bs&Block&Before).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(Ycoc input ctxt s0 k u D Path)as(_&_&_&_&_&_&_&_&_&_&_&_&_&lo' &ws' &other&_&H&A&_).
rewrite Block in H;injection H as<-;exact A.
- apply(Y2D b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl&rows&cnt&P&C&B&G&Top& [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import Qg1 QaX QaZI Qafd.
Theorem YeiA input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->Ya h(strlit "si")si ->memory h si=Word pl ->exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YaJ(w2n bs)(globals h) /\YMY h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&At&Path).
destruct(Yei9 input ctxt s0 k st D At)as(i&payload&bs&Si&O&P&B&Fl&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data st h payload arr n(YN _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_&Mem&G&_&_&Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as<-;rewrite Mem,O in Obj;injection Obj as<-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(Y2D st h payload bs bs Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qb25.
Module Qb26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qdf Qg1 Qep Qac Qan Qai QhI QaM QaZ8 QaZH QaVK Qcw.
Import extra.
Import Qb23 Qb24 QaVK.
Local Lemma YeiB {F}(s:state 64 F)f body params sh pc rt p:code s=Yi ->FLOOKUP Yi f=Some([(strlit "si",One)],(body,sh)) ->lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->Ya(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate]. Qed.
Import Qb25 QgP Qag.
Theorem YeiC input ctxt s0 k h bindings rt fin ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start Yy7 h ->QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]YgG bindings rt ->let en:=set_locals bindings(dec_clock h)in evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory fin si=Word pl/\YaJ(w2n hdr)(globals fin) /\YMY fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start YgG en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yei7 input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values&Rows&Gap&Fit&PlOrder&Front&SiOrder&After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs&Args&Lookup&_);rewrite A in Args;injection Args as<-.
assert(Param:Ya en(strlit "si")si)by(exact(YeiB h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(YeiA input ctxt s0 k h si pl D To Si Obj)as(bs&Block&Bfloor&FitB&row&cnt&Arow&Lcnt&Small&_&Ext&_).
rewrite Arr in Arow;injection Arow as<-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yao _ _(proj1 QgP.block_pointer_after_init)(YgG,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(Ycx4 input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- split;[eapply YcpA;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply Yq;pose proof(w2n_lt hdr);lia).
destruct(Ycx4 input ctxt s0 k _ fin hdr si pl arr n ret lower(pl+n2w 32)%w arr(n2w n)D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Arr(eq_ind_r(fun a=>memory h a=Word(n2w n))Count Off))ltac:(lia)ltac:(lia)PlOrder Prior Saved Run Time)as(P&L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(Yei8 input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values Rows Prior Saved Run Time).
Qed.
End Qb26.
Module Qb27.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qg1 Qep Qac Qak Qan Qai QhI QaM QaZ8 QaVK.
Import extra.
Import QaVK Qb26 QhL QaXm QaX QbN.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]Ycql Yy7 YqJ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeiD input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start YqJ site ->exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory site si=Word pl/\YaJ(w2n hdr)(globals site) /\YMY site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h&To&q&b& [= <-] &Bind&q2&u& [= <-] &Sk&_& <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as<-.
destruct(Ymq[seq_second]Ycql _ _ _ _ _ YqJ h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)as(pc&ls&rt&rv&fin&Act&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
destruct Act as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(YeiC input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si&pl&hdr&Block&Si&En&Front&Gap&Obj&Cap&Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End Qb27.
