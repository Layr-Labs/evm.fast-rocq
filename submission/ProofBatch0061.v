From Candidate Require Import ProofBatch0000 ProofBatch0011 ProofBatch0003 ProofBatch0032 ProofBatch0021 ProofBatch0044 ProofBatch0007 ProofBatch0023 ProofBatch0034 ProofBatch0038 ProofBatch0024 ProofBatch0013 ProofBatch0025 ProofBatch0018 ProofBatch0012 ProofBatch0004 ProofBatch0047 ProofBatch0039 ProofBatch0029 ProofBatch0049 ProofBatch0046 ProofBatch0035 ProofBatch0059 ProofBatch0020 ProofBatch0040 ProofBatch0026 ProofBatch0052 ProofBatch0036 ProofBatch0001 ProofBatch0002 ProofBatch0028 ProofBatch0010 ProofBatch0014 ProofBatch0006 ProofBatch0045 ProofBatch0022 ProofBatch0060 ProofBatch0005 ProofBatch0054 ProofBatch0053 ProofBatch0055 ProofBatch0051 ProofBatch0050 ProofBatch0043 ProofBatch0009 ProofBatch0041 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0037 ProofBatch0042 ProofBatch0056 ProofBatch0057 ProofBatch0017 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
Module QvC.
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
Import QT QN Qae Qad QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qc7 ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QG Qbg QaW QgF Qci Qai Qar Qcb QaXK Qad QQ Qac QbH QaJ Qbp.
Local Opaque guestAst.
  Theorem YTb {F} mark site(start en:state 64 F)lower: (forallb(cut_entry Yim mark Yv3)(functions guestAst)=true/\ Yfu Yim mark Yv3 QG.entry_call=true/\ Yfu Yim mark Yv3 site=false/\ forallb(YaF mark Qc7.writer_family)(functions guestAst)=true/\ excludes_site mark Qc7.writer_family YtK=true/\ forallb(YaF mark YQp)(functions guestAst)=true/\excludes_site mark YQp Yqw=true/\ mark Yas=false/\mark(Seq Yqw YsO)=false/\mark site=true) ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start site en ->lower<=clock en ->exists bo initial,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\ reached QG.entry_call start Yas initial/\Yn initial bo/\reached Yas initial site en.
Proof.
intros(Closed&Root&Bad&Writers&Xa&T&Ex&NoInit&NoClear&Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_&_&_&Only&_&Checked&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q&s&K&At&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ Path);lia]. }
destruct A as(bo&fp&sp&Ps&Os).
exists bo,s;split;[|exact(conj At(conj(proj1 Ps)Path))].
destruct block_output_name_checked as(Gtable&Gtail&_).
change(reached(Seq YtK(Seq Yqw YsO))s site en)in Path.
change(mark(Seq YtK(Seq Yqw YsO))=false)in NoInit.
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(p&a&Edge&R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaU _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya5 _ _ _ _ R)as[(E&_)|(p&t&Edge2&Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaU _ _ T _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtK,_)=(None,_) |- _=>destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B&Pa&Oa&Space)end.
match goal with Run:evaluate(Yqw,_)=(None,_) |- _=>pose proof(YcpM _ _ bo(YfB _ _ _ _(proj1 Ms)Edge)B(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Run)as G end.
pose proof(YfB _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
rewrite(proj2(Yai _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End QvC.
Module Qagw.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qbb QaE.
Definition receipt_journal {F}(s:state 64 F)(out:word 64):=exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\w2n log+YP<=w2n out.
End Qagw.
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
Import Parameters.
Import QN QT QQ QaP Qh5 Qeg Qae QJ Qaf Qdo QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf Qdu Qhl QbL QagY QT QN QJ Qaf QhS Qa7 Qae QG QY QQ Qbb QaP Qgv QaM Qdo QaMl.
Import Qbv Qag ProtectedGlobal Qdr Qc7 Qea.
Import words alignment.
Import QT QN QJ Qae QG QhS QY QQ QaP Qea Qdr Qc7 Qhf QaM Qdu Qbv Qbg Qa7 QaW Qag Qbb Qaf.
Import alist.
Import option.
Import QT QaP QQ Qaf QJ Qab QN Qae Qa7 Qcb QY Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybe.
  Import SourceSemantics.
Import QcH QnX QDZ Qa7 Qbg.
Theorem YdVU input ctxt s0 k s bo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yas s ->Yn s bo ->exists bs,w2n bs+80<=w2n bo/\forall p u,reached Yas s p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Reach)as C.
destruct(YcTf input ctxt s0 k st D Reach)as(hp&Heap&Hi&bs&tab&Bs&Slot&Low&Gap&End&Rep).
assert(Floor:Ykg(Ylf(w2n bs+80))st)by(exists hp;split;[exact Heap|lia]).
destruct(YpQ Yim YeH st s Yas(w2n bs+80)output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old&Ptr&Bound&_).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
exists bs;split;[exact Bound|intros p u Path].
exact(eq_trans(proj2(Yai _ _(proj1 QnX.block_pointer_after_init)_ _ _ _ C(proj2 QnX.block_pointer_after_init) (reached_trans _ _ _ _ _ _ Sub Path)))Bs).
Qed.
End Qagx.
Module QVA.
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
Import QN QT QQ QaP Qh5 Qeg Qae QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf Qdu Qhl QbL QagY QT QN QJ QhS Qae QG QQ Qbb QaP Qgv QaM QaMl.
Import Qbv ProtectedGlobal Qc7.
Import words alignment.
Import QT QN QJ Qae QG QhS QQ QaP Qc7 Qhf QaM Qdu Qbv Qbg QaW Qbb.
Import alist.
Import option.
Import QT QaP QQ QJ Qab QN Qae Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybe.
  Import SourceSemantics.
Import QDZ Qbg Qagx QMb QSs.
Theorem YdVV input ctxt s0 k s bo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yas s ->Yn s bo ->Y0N start bo.
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVY input ctxt s0 k st Yas s D Reach Sub)as(key&bs&Key&B&Low).
destruct(YdVU input ctxt s0 k s bo D M At H)as(bs' &Fit&Glob).
rewrite(Glob _ _(reached_root _ _))in B;injection B as<-.
intros other G;fold start in Key;rewrite Key in G;injection G as<-;lia.
Qed.
End QVA.
Module QVB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah QVA QSs QcV QUV QPK QSc Qey QeL QnM QGu QJ Qaq SiteTracker QU QG QQ QN QT QY Qaw Qb7 Qad Qae Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Example receipt_tail_slots:forallb(fun k=>keeps_local k YjN&&nobind k YjN) [strlit "txs";strlit "rcs";strlit "ntx"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QagC.
Theorem YdVW input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start -> (forall u w,reached QG.entry_call start Yul u ->Ya u(strlit "ntx")w ->exists n,n<=2^32/\n2w n=w) ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start Yul source/\reached QG.entry_call start YjN rows/\lreach YjN rows site caller/\ Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\ Y0N start tx/\Y0N start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yy/\Yn rows top.
Proof.
intros D start Sites Counts En Path Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
destruct(YdRv _ _ _ _ en caller _ _ receipt_binding_before_builders Path Here)as(u&At&To).
pose proof(reached_trans _ _ _ _ _ _ En At)as Pub.
destruct(YcpO start u M B Sites Pub)as(bo&tx&w&rc& (init&Begin&BoHeap) &Tx&N&Bo&Dom&Slot&Gap&Fit&Hp&Cap).
pose proof(YdVV input ctxt s0 k init bo D M Begin BoHeap)as Scratch.
destruct(Counts u w Pub N)as(n&Bound& <-).
destruct(Yl9 _ _ _ _ _ _ _ _ To)as[(-> &_)|(body&ls&rt&val&z&Enter&Run&Sh&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
pose proof Enter as(vs&Args&Look&Tick).
assert(Ret:rt=One)by exact(proj2(proj2(YdSH u _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Pub)YeA Look))).
assert(Edge:reached QG.entry_call start YjN(set_var(strlit "rcs")val(set_locals(locals u)z)))by(eapply reached_child;[exact Pub|eapply continuation_run;[exact Enter|exact Run|exact Sh|rewrite Ret;exact Sh]]).
destruct(YcpC u vs Args)as(arg&A& ->).
unfold Ya in A;rewrite N in A;injection A as<-.
destruct(Yoy u _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Pub)YeA Enter Args)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdX st z(YHN(n2w n))val(YJ _ _(proj1 M)_ _ Pub)eq_refl Run)as(ptr&P0&Space&Limit& -> &Mem&G)end.
change(Yn u ptr)in P0;unfold Yn in Hp,P0;rewrite Hp in P0;injection P0 as<-.
specialize(Space Cap).
assert(Bytes:w2n(YHN(n2w n))=16*n+16).
{ unfold YHN,word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(n<=4294967296)in Bound;rewrite !N.mod_small by lia;lia. }
lazymatch type of Rest with lreach _ ?st _ _=>set(rows:=st)in*end.
assert(Local:forall key,In key[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)key=FLOOKUP(locals rows)key).
{ intros key In;apply(Yjq key YjN rows site caller);[|exact Rest].
exact(proj1(forallb_forall _ _)receipt_tail_slots key In). }
exists u,rows,tx,rc,n,(Yab rc(YHN(n2w n)));split;[exact Pub|split;[exact Edge|split;[exact Rest|]]].
unfold Ya;rewrite !Local by(cbv;tauto);unfold rows;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Tx|split;[reflexivity|split;[exact N|]]];rewrite Bytes in Fit,Space.
split;[intros key K;specialize(Scratch key K);lia|split;[intros key K;specialize(Scratch key K);lia|]].
split;[exact Bound|split;[lia|split;[lia|split;[exact Limit|]]]].
unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QVB.
Module Qagy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagW QVB QSs QnM Qaq QJ SiteTracker QG Qah QQ Qb7 QcE QU Qaw Qae QT QZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem YdVX input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start Yul source/\reached QG.entry_call start YjN rows/\lreach YjN rows site caller/\ Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\ Y0N start tx/\Y0N start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\ w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yy/\Yn rows top.
Proof.
intros D start Sites En Path Here.
refine(YdVW input ctxt s0 k en site caller args D Sites _ En Path Here).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[Pr Sv].
intros u w Pub N;destruct(YdTJ start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdTL input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yl in Stored;rewrite Word in Stored;injection Stored as<-.
exists n;auto.
Qed.
Theorem YdVY input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start Yul source/\lreach YjN rows site caller/\ Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\ Y0N start tx/\Y0N start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\ w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yy/\Yn rows top.
Proof.
intros D start Sites En Path Here.
destruct(YdVX input ctxt s0 k en site caller args D Sites En Path Here)as(u&rows&tx&rc&n&top&Pub&_&Rest&All).
exists u,rows,tx,rc,n,top;exact(conj Pub(conj Rest All)).
Qed.
End Qagy.
Module QUW.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qav QaW.
Import words.
Import Qdo Qe9 Qc7 Qbv Qbg QaW QgF Qci Qai Qar Qad QQ Qea Qdr Qav QbH QaJ Qbp QiP QfT QB1 Qgi Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Definition YdVZ(receipt:bool):=if receipt then strlit "rls" else strlit "logs".
Definition YdVa:list(exp 64):=[Const(n2w 8);Const(n2w 16)].
Definition YdVb receipt(p:prog 64):=match p with|DecCall k One f[Const w;Const n]_=>bool_decide(k=YdVZ receipt) &&bool_decide(f=strlit "lst_new") &&bool_decide(w=n2w 8) &&bool_decide(n=n2w 16) |_=>false end.
Definition YdVc(p:prog 64):=match p with DecCall _ _ _ _ q=>YD7 q|_=>false end.
Definition YdVd:=fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"alloc";"trap_with"]).
Example block_list_cuts:forall receipt,forallb(cut_entry(YdVb receipt)Y36 Yv3)(functions guestAst)=true/\ Yfu(YdVb receipt)Y36 Yv3 QG.entry_call=true/\ Yfu(YdVb receipt)Y36 Yv3 Ybe=false/\ forallb YdVc(YeM(YdVb receipt)QG.entry_call)=true/\ forallb(YaF Y36 YdVd)(functions guestAst)=true/\ forallb(YaF(YdVb receipt)YmW)(functions guestAst)=true/\ forallb(YaF(YdVb receipt)YjX)(functions guestAst)=true.
Proof. destruct receipt;vm_compute;repeat split;reflexivity. Qed.
Lemma YdVe receipt p:YdVb receipt p=true ->exists tail,p=DecCall(YdVZ receipt)One(strlit "lst_new")YdVa tail.
Proof. destruct p;try discriminate;unfold YdVb;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as(((K&N) &W) &Cap).
apply bool_decide_spec in K,N,W,Cap;subst;eauto.
Qed.
Definition YdVf {F}(s:state 64 F):=set_locals((FEMPTY|+ (strlit "esz",ValWord(n2w 8))) |+ (strlit "cap",ValWord(n2w 16)))(dec_clock s).
Lemma YdVg {F}(s:state 64 F)b ls rt:code s=Yi ->QJ.entry_call s(strlit "lst_new")YdVa b ls rt ->b=Yh guestFn_lst_new/\set_locals ls(dec_clock s)=YdVf s.
Proof.
intros C(vs&A&L&_);injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;split;reflexivity|discriminate L].
Qed.
Local Opaque guestAst Yi YeM Ybe.
Theorem YdVh {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybe en ->lower<=clock en ->exists tail s ret l data hp,reached QG.entry_call start(DecCall(YdVZ receipt)One(strlit "lst_new")YdVa tail)s/\ evaluate(Yh guestFn_lst_new,YdVf s)=(Some(panSem.Return(ValWord l)),ret) /\ Yn s l/\ reached QG.entry_call start tail(set_var(YdVZ receipt)(ValWord l)(set_locals(locals s)ret)) /\ Yfa ret l data 0 16/\ w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp/\ reached tail(set_var(YdVZ receipt)(ValWord l)(set_locals(locals s)ret))Ybe en.
Proof.
intros M Base Prior Saved Visit Time.
destruct(block_list_cuts receipt)as(Closed&Root&Bad&Tails&Ex&NoArena&NoInit).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(cmd&s&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Mark)as Member.
apply forallb_forall with(x:=cmd)in Tails;[|exact Member].
destruct(YdVe _ _ Mark)as(tail& ->).
pose proof(YJ _ _(proj1 M)_ _ Seen)as C.
assert(A:YZ s).
{ eapply(Yli(YdVb receipt)start s _ lower);try eassumption;try reflexivity;try solve[intros;reflexivity|destruct receipt;vm_compute;reflexivity|pose proof(Yay _ _ _ _ Path);lia]. }
destruct A as(l&fp&sp&Ptr&Ord).
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(q&caller&Edge&Rest)];[discriminate E|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Ex _ _ _ _ _ _ C H(eq_refl:YdVd(strlit "lst_new")=true))as No end.
pose proof(YaU _ _ Ex _ _ _ _(YfB _ _ _ _ C Edge)No Rest)as X;destruct block_output_dominates_messages as(_&_&_&_&_&_&Yes);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdVg _ _ _ _ C H)as(Body&State);subst;rewrite State in*end.
match goal with Run:evaluate(Yh guestFn_lst_new,YdVf s)=(Some(panSem.Return ?rv),?ret) |- _=>destruct(YdJZ(YdVf s)ret l rv C(proj1 Ptr)(proj1(proj2 Ord))Run)as(esz&cap&Esz&Cap&Next&Room& -> &Header&Words);change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap;injection Esz as<-;injection Cap as<-;set(data:=Yab l(n2w 24))in*;set(next:=Yab data(n2w 128))in*;change(Yn ret next)in Next;change(w2n data+128<=w2n next<=w2n Yy)in Room end.
lazymatch type of Rest with reached ?tail0 ?st _ _=>set(caller:=st)in*end.
assert(Floor:Ykg(Ylf(w2n data+128))caller)by(exists next;exact(conj Next Room)).
destruct block_output_dominates_messages as(_&_&_&_&Writers&_&Yes).
destruct(YpQ _ _ _ _ _ _ Writers(YfB _ _ _ _ C Edge)Tails Floor Rest Yes)as(hp&Heap&Lo).
lazymatch type of Rest with reached ?tail0 _ _ _=>eexists tail0,s,_,l,data,hp end;split;[exact Seen|split;[eassumption|split;[exact(proj1 Ptr)|split;[eapply reached_child;eassumption|split;[exact Words|]]]]].
exact(conj(proj1 Header)(conj Lo(conj Heap Rest))).
Qed.
End QUW.
Module QMB.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QG Qav QaW.
Import words.
Import Qe9 Qc7 Qbv Qbg QaW QgF Qav QiP QfT.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QnM Qam.
Definition YdVi(p:prog 64):=match p with DecCall k One f _ _=>bool_decide(k=strlit "rcs") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition YdVj:=Store(YfH(strlit "bo")32)(Var Local(strlit "rcs")).
Definition Y5a:=match YjN with Seq _ q=>q|_=>Skip end.
Example receipt_array_cuts:forallb(cut_entry YdVi Y36 Yv3)(functions guestAst)=true/\ Yfu YdVi Y36 Yv3 QG.entry_call=true/\ Yfu YdVi Y36 Yv3 Ybe=false/\ YeM YdVi QG.entry_call=[Yul] /\ forallb(YaF YdVi YmW)(functions guestAst)=true/\ forallb(YaF YdVi YjX)(functions guestAst)=true/\ YD7 YjN=true/\ YjN=Seq YdVj Y5a.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QMB.
Module Qagz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdo Qc7 QMB QnM Qav SiteTracker Qaq QJ Qa5 Qae Qad QN.
Open Scope N_scope.
Local Definition YdVk(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaF YdVk writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdVl {F}(rows caller:state 64 F)site args top:code caller=Yi ->lreach YjN rows site caller ->YN site(strlit "build_mpt_indexed")args ->Yn rows top ->w2n top<=w2n Yy ->exists mark,Yn caller mark/\w2n top<=w2n mark<=w2n Yy.
Proof.
intros C Path Here Hp Fit.
assert(P:=Yaa _ _ _ _ Path).
assert(C0:code rows=Yi)by(rewrite<-(YlT _ _ _ _ P);exact C).
assert(On:YdVk site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
refine(YpQ YdVk YjN rows caller site(w2n top)outside_writers C0 ltac:(pose proof receipt_array_cuts;tauto)_ P On).
exists top;split;[exact Hp|lia].
Qed.
End Qagz.
Module Qah0.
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
Import Qagy Qagz QSs QafW QSc QhW Qfm Qae Qaf Qaq SiteTracker QeL QU QG Qb7 QJ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma YdVm {A B}(f:A->option B)x y z a b vs:f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z);[intros _;eexists;reflexivity|discriminate]. Qed.
Definition YdVn {F}(start:state 64 F):=forall en site caller key root arr n mark,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller -> ((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->YN site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->Yn caller mark ->w2n arr+16*n<=w2n mark ->Yol caller arr mark n.
Definition YdVo {F}(start:state 64 F):=forall en site caller args ls,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->Some args=List.nth_error Y3A 2 ->YdQ9 start(set_locals ls(dec_clock caller)).
Theorem YdVp input ctxt s0 k en site caller args ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->YdVn start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One -> (Some args=List.nth_error Y3A 0 \/Some args=List.nth_error Y3A 1) ->YdQ9 start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values En Path Here Enter Which.
destruct(YdVY input ctxt s0 k en site caller args D Sites En Path Here)as(source&rows&tx&rc&n&top&_&Tail&Tx&Rc&N&TxOrder&RcOrder&Bound&TxRoom&RcRoom&Fit&Hp).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code caller=Yi)by exact(Ydb _ _ _ _(YJ _ _ Cs _ _ En)Path).
destruct(YdVl rows caller site args top C Tail Here Hp Fit)as(mark&Mark&High&Cap).
assert(Build:forall key root arr,((key=strlit "txs" /\root=strlit "txroot" /\arr=tx) \/(key=strlit "rcs" /\root=strlit "rroot" /\arr=rc)) ->args=[Var Local key;Var Local(strlit "ntx");Var Local root] ->YdQ9 start(set_locals ls(dec_clock caller))).
{ intros key root arr Ch ->.
assert(Ar:Ya caller key arr)by(destruct Ch as[(-> & -> & ->)|(-> & -> & ->)];assumption).
assert(Order:Y0N start arr)by(destruct Ch as[(_&_& ->)|(_&_& ->)];assumption).
assert(Room:w2n arr+16*n<=w2n mark)by(destruct Ch as[(_&_& ->)|(_&_& ->)];lia).
assert(V:Yol caller arr mark n)by(eapply(Values en site caller key root arr n mark En Path);try eassumption;tauto).
pose proof Enter as(vs&Args&Lookup&Tick).
destruct(YdVm(eval caller) (Var Local key) (Var Local(strlit "ntx")) (Var Local root)_ _ _ Ar N Args)as(out&A).
destruct(Yoy caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_& ->).
exists mark,arr,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y5M;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]]. }
destruct Which as[Which|Which];injection Which as ->.
- apply(Build(strlit "txs")(strlit "txroot")tx);[left;auto|reflexivity].
- apply(Build(strlit "rcs")(strlit "rroot")rc);[right;auto|reflexivity].
Qed.
Theorem YdVq input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->YdVn start ->YdVo start ->Y7Q start.
Proof.
intros D start Sites Values Withdraw en site caller args ls En Path Here Enter Which.
destruct Which as[<-|[<-|[<-|[]]]].
- apply(YdVp input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);left;reflexivity.
- apply(YdVp input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);right;reflexivity.
- exact(Withdraw en site caller _ ls En Path Here Enter eq_refl).
Qed.
End Qah0.
Module Qah1.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qag3 Qag5 QagD QagS Qah0 QbY QSc QSs QaP Qae Qaf QN QT QJ SiteTracker Qaq Qad QeL QG Qb7 QQ Qaw Qah Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdVr input ctxt s0 k block s site caller args hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->YdVn start ->reached QG.entry_call start Yi8 block ->lreach Yi8 block tx_root_allocation s ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3A 2 ->Yn s hp ->w2n hp<=w2n Yy -> (forall a,cells frame a ->w2n YG<=w2n a/\Y0N start a/\w2n a+8<=w2n hp) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites Values At Start Trail Here Which H0 Limit Cells Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdS3 block s caller site args hp frame C Start Trail Here Which H0 Limit Held)as(b&top&AtB&R&Hb&Before&Cap&Fb).
{ intros u z key x y dst mark actual Earlier L Out Hp Low Fit Bound F0 Run.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L))as Call.
eapply(YdSJ input ctxt s0 k u z x y(strlit key)dst mark frame D Sites Call).
- intros ls En;eapply(YdVp input ctxt s0 k block _ u _ ls D Sites Values At L);[split;reflexivity|exact En|exact Earlier].
- exact Out.
- exact Hp.
- pose proof(w2n_lt mark);lia.
- intros a Own;destruct(Cells a Own)as(Front&Key&Old);repeat first[assumption|split|left;lia|lia].
- exact F0.
- exact Run. }
eapply(YdSx start b caller site args top frame M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ AtB))R Here Hb Cap);[|exact Fb].
intros a Own;destruct(Cells a Own)as(Front&_&Old);split;[exact Front|lia].
Qed.
End Qah1.
Module Qah2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaey Qaf1 QcC Qaf Qaq QG SiteTracker QJ Qav QN QT Qey.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:forallb(Yrn builder_shape builder_named)(functions guestAst)=true/\ forallb(YaF(Yip builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QeL QSc Qag3 QbY.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YdVs {F}(start s caller:state 64 F)site args:code start=Yi ->reached QG.entry_call start tx_root_allocation s ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3A 2 ->exists block,reached QG.entry_call start Yi8 block/\lreach Yi8 block tx_root_allocation s.
Proof.
intros C Path Trail Here Which.
destruct(YPl _ _ _ _ Path)as[Local|(p&initial&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Yf2 _ _ _ _ _ _(YdS1 _ _ _ _ _ _ Local Trail)Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yf2 _ _ _ _ _ _(YdS1 _ _ _ _ _ _ Local Trail)Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdOy(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0060.QSc.lists_checked)in M.
destruct ProofBatch0060.QSc.declarations as(B&S);destruct ProofBatch0060.QSc.lists_checked as(_&BA&_).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;injection Which as ->;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=Yi8)by(unfold Yi8;congruence);subst pc;eauto.
Qed.
End Qah2.
Module Qah3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qaq QG QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import Qan Qad Qah Qaa QafQ Qb7 QeL QbY.
Import Qaft QafP QQ QU Qef Qafx Qag1 QSs SiteTracker.
Import extra.
Lemma YdVt input ctxt s0 k en si0 pl0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->w2n YG<=w2n(pl0+n2w 56)%w/\ Y0N start(pl0+n2w 56)%w.
Proof.
intros D start At Input Payload.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQf start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yoy h _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdRV input ctxt s0 k h si pl D To Si Obj)as(Front&Gap&_&Keys).
assert(Cap64:w2n Yy+56<dimword 64)by(vm_compute;reflexivity).
unfold Y0N;rewrite Yo by lia;split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Theorem YdVu input ctxt s0 k block site caller args pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl ->w2n YG<=w2n(pl+n2w 56)%w/\Y0N start(pl+n2w 56)%w.
Proof.
intros D start Sites At Path Here Pl.
destruct(YdRh input ctxt s0 k block site caller D Sites At(Yaa _ _ _ _ Path))as(rows&arr&n&hdr&mark&_&_&_&_&_&_&_&_&_&_&_&en&si&p&Header&Si&Obj&_&_&InSi&InObj&_).
pose proof(YdRq block caller site args si p InSi InObj Path Here)as Pc.
unfold Ya in Pc;rewrite Pl in Pc;injection Pc as<-.
exact(YdVt input ctxt s0 k en si pl D Header Si Obj).
Qed.
Import QaP QgX.
Lemma YdVv {F}(start:state 64 F)pl arr mark n:w2n YG<=w2n(pl+n2w 56)%w ->Y0N start(pl+n2w 56)%w ->w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->forall a,cells(YdRr pl arr mark n)a ->w2n YG<=w2n a/\ Y0N start a/\w2n a+8<=w2n mark.
Proof.
intros Front Keys Gap Room a Cell.
assert(Order:w2n(pl+n2w 56)%w<=w2n a/\ w2n a+8<=w2n mark).
{ destruct Cell as[Eq|(j&J& [->| ->])].
- change(a=(pl+n2w 56)%w)in Eq;subst a;lia.
- rewrite(Yo arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
- unfold YmO;rewrite(Yo arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia. }
split;[lia|split;[intros key K;specialize(Keys key K);lia|lia]].
Qed.
End Qah3.
Module Qsw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qag3 QaM SiteTracker QeL Qey Qaq QJ.
Open Scope N_scope.
Fixpoint first_mark_before_call(mark:prog 64->bool)name p:option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ q=>first_mark_before_call mark name q|DecCall _ _ f _ q=>if bool_decide(f=name)then None else first_mark_before_call mark name q|Seq a b=>match allcalls name a with[]=>first_mark_before_call mark name b|_=>None end|_=>None end.
Lemma YtP {F} mark name p q(s u:state 64 F)target args:first_mark_before_call mark name p=Some q ->lreach p s target u ->YN target name args ->exists mid,caller_path mark q mid p s/\lreach q mid target u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[first_mark_before_call]in Check;lazymatch type of Check with context[if mark ?p then _ else _]=>destruct(mark p)eqn:On in Check end;try solve[injection Check as<-;exists entry;split;[apply at_mark;exact On|exact Path]];try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&t&Edge&Rest)];[contradiction|].
inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(allcalls name p1)eqn:No in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[contradiction| |].
+pose proof(Yf2 _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
+destruct(IHp2 _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(bool_decide _)eqn:N in Check;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)].
+destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
+inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
Lemma YAH {F} mark q(t:state 64 F)p s:caller_path mark q t p s ->lreach p s q t.
Proof.
induction 1;[apply lr0| | |];eapply YdS1;[eapply lrs;[apply lr0|eapply l_dec;eassumption]|exact IHcaller_path|eapply lrs;[apply lr0|apply l_seqr;eassumption]|exact IHcaller_path|eapply lrs;[apply lr0|eapply l_cont;eassumption]|exact IHcaller_path].
Qed.
End Qsw.
Module Qah4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qag3 QnM Qb8 Qdo Qc7 Qe9 Qav QJ Qae Qad QN QaS.
Open Scope N_scope.
Local Example txroot_outside_heap_writers:forallb(YaF(Yvu(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example beacon_tracks_floor:YD7 YaO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdVw {F}(s t:state 64 F)low:code s=Yi ->YaK low(globals s) ->reached YaO s tx_root_allocation t ->exists hp,Yn t hp/\low<=w2n hp<=w2n Yy.
Proof.
intros C Floor Path;exact(YpQ(Yvu(strlit "txroot"))YaO s t tx_root_allocation low txroot_outside_heap_writers C beacon_tracks_floor Floor Path eq_refl).
Qed.
End Qah4.
Module Qah5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaP Qafc QY QJ Qaq SiteTracker QbY Qb7 QG QaS QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdo Qc7 QUA QSc QhW Qaf QY QeL QT Qag1 Qag2 QSs QZ Qdb Qef QaP.
Local Lemma YdVx {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists value,f y=Some value.
Proof. cbn[OPT_MMAP];destruct(f x), (f y)eqn:Y;try discriminate;eauto. Qed.
Theorem YdVy input ctxt s0 k block site caller args ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3A 2 ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One -> (forall t bo pl arr n mark,reached Yi8 block YaO t ->lreach YaO t site caller ->Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)YYQ=Some(ValWord arr) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaK(w2n bo+88)(globals t) ->w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(YdRr pl arr mark n)mark ->holds(YdRr pl arr mark n)(memory t) ->holds(YdRr pl arr mark n)(memory caller)) ->YdQ9 start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites At Path Here Which Enter Preserve.
destruct(YdRs input ctxt s0 k block site caller args D Sites At Path Here)as(t&bo&pl&arr&n&mark&Reach&Tail&Pl&Ptr&Bound&Fits&Room&Gap&Order&Bo&Floor&Below&Held).
destruct(Preserve t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held)as(_&CountWord&Values).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ct:code t=Yi)by exact(YJ _ _ Cs _ _(reached_trans _ _ _ _ _ _ At Reach)).
pose proof(Yaa _ _ _ _ Tail)as Rest.
assert(On:ProofBatch0060.Qag2.YdRt site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct ProofBatch0060.Qag2.frontier_checks as[Outside Flow].
destruct(YpQ _ YaO t caller site(w2n bo+88)Outside Ct Flow Floor Rest On)as(top&Hp&High).
change(Some args=Some[Var Global YYQ;Yj8(strlit "pl")56;Var Local(strlit "wroot")])in Which;injection Which as ->.
pose proof Enter as(vs&A&Look&Tick).
destruct(YdVx _ _ _ _ _ A)as(value&Read).
destruct(Yg4 _ _ _ Read)as(w& ->).
destruct(YMK _ _ _ _ Read)as(x&X&W).
unfold Ya in X;rewrite Pl in X;injection X as<-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold Yl in W;rewrite CountWord in W;injection W as<-.
destruct(ProofBatch0060.Qag2.YdRu(eval caller) (Var Global YYQ) (Yj8(strlit "pl")56) (Var Local(strlit "wroot"))_ _ _ Ptr Read A)as(out&Args).
destruct(Yoy caller _ _ _ _ _ _ _ _ _(YJ _ _ Ct _ _ Rest)builder_decl Enter Args)as(_& ->).
exists top,arr,n;split;[|split;[intros _;exact Order|lia]].
split;[exact Hp|split;[reflexivity|split;[reflexivity|split;[exact Bound|split;[lia|]]]]].
apply(Ycg2 caller caller arr mark mark top n Values Room ltac:(lia));auto.
Qed.
End Qah5.
Module QTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaXf QeX Qab QaP Qo3 QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdVz(p:prog 64):=match p with Assign Global _ _=>true|_=>YQx p end.
Lemma YdW0 {F} root(start:state 64 F)frame p:YdVz p=true ->YGQ root start(fun s=>holds frame(memory s))p.
Proof.
destruct p;try solve[apply Ycqw];try discriminate.
destruct v;[discriminate|];intros _ s t r R E Good Held;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]in E;[destruct(is_valid_value _ _ _ _)in E|];injection E as<- <-;exact Held.
Qed.
Fixpoint returning_memory_reader(depth:nat)f:bool:=if bool_decide(f=strlit "trap_with")then true else match depth with|O=>false|S d=>match FLOOKUP Yi f with|Some(_, (p,_))=>checked_frame_control YdVz(returning_memory_reader d)p|None=>false end end.
Lemma YdW1 {F} root(start:state 64 F)frame depth:code start=Yi ->Yyg root start(fun s=>holds frame(memory s))(returning_memory_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_memory_reader]in Safe;destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YO8 in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YRh _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YNv root start _ C YdVz(returning_memory_reader d)IH(YdW0 root start frame)b Safe s t _ R Run Logic.I).
Qed.
End QTQ.
Module Qah6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QTQ QeX QaM QJ QN Qab QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint prefix_frame_check(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=if mark p then true else match p with|Dec _ _ _ q=>prefix_frame_check mark allow q|Seq a b=>checked_frame_control YdVz allow a&&prefix_frame_check mark allow b|DecCall _ _ f _ q=>allow f&&prefix_frame_check mark allow q|_=>false end.
Definition YdW2:=List.map strlit["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";
"decode_transaction";"process_transaction";"process_withdrawals";"process_general_purpose_requests";
"build_block_access_list_rlp";"compute_state_root"].
Definition YdW3 f:=existsb(fun k=>bool_decide(f=k))YdW2.
End Qah6.
Module Qah7.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah4 Qb8 QG QN QT QJ Qaf SiteTracker Qac QQ Qb7 QcE Qci QlZ QaS QaP Qae Qc7 Qav Qab Qaw Qah QiP QfT Qar Qdo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition YdW4(p:prog 64):=match p with|Seq(panLang.Call(Some(Some(Global,k),None))f[Const _])_=>bool_decide(k=strlit "ts" /\f=strlit "alloc") |_=>false end.
Local Example fresh_tx_exclusions:forallb(YaF YdW4 YmW)(functions guestAst)=true/\ forallb(YaF YdW4 YjX)(functions guestAst)=true/\ forallb(YaF YdW4 Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdW5 input ctxt s0 k b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YaO b ->YaK low(globals b) ->reached YaO b(Yh guestFn_state_fresh_tx)s -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(Yf6 _ M Base(Yf7 _(proj1 M)Sites))as(Prior&Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct fresh_tx_exclusions as(A&I&W).
assert(Arenas:YZ s).
{ refine(Yli YdW4 start s(Yh guestFn_state_fresh_tx)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp&fp&sp&Ptr&O).
destruct(YpQ YdW4 YaO b s(Yh guestFn_state_fresh_tx)low W C Qah4.beacon_tracks_floor Floor Site eq_refl)as(mark&Hp&Bound).
pose proof(proj1 Ptr)as H;change(Yn s hp)in H;unfold Yn in H;rewrite Hp in H;injection H as<-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(YbDq s t ret a(path_mapped _ _ _ _ M R)Run mark fp sp Ptr O ltac:(lia))as(next&_&_&_&Same);exact Same.
Qed.
End Qah7.
Module Qah8.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah6 QN QT QJ SiteTracker QaP Qc7 Qab QiP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaM.
Definition YdW6 f:=YdW3 f&&negb(bool_decide(f=strlit "state_fresh_tx")).
End Qah8.
Module QQv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QTQ QeX QaM QJ QN Qaf Qab QaP QnM Qb8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint contextual_prefix_check(special mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=if mark p then true else match p with|Dec _ _ _ q=>contextual_prefix_check special mark allow q|Seq a b=>checked_frame_control special allow a&&contextual_prefix_check special mark allow b|DecCall _ _ f _ q=>allow f&&contextual_prefix_check special mark allow q|_=>false end.
Theorem YdW7 {F} root(start:state 64 F)frame special mark allow q u p s:code start=Yi ->(forall p,special p=true ->YGQ root start(fun st=>holds frame(memory st))p) ->Yyg root start(fun st=>holds frame(memory st))allow ->caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->reached root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply reached_child;[exact At|apply dec_run;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply reached_child;[exact At|apply seq_right_run;assumption]|].
exact(YNv root start _ C special allow Calls Special a Head s mid None(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply reached_child;[exact At|eapply continuation_run;eassumption].
+pose proof H0 as(vs&Args&Look&Tick);rewrite(YJ _ _ C _ _ At)in Look.
assert(Body:reached root start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply bound_run;exact H0]).
exact(Calls f vs pc ls rt Allowed Look _ mid v Body H1 Held).
Qed.
Import Qah8 Qmf.
Definition YdW8(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1) |_=>false end.
Lemma YdW9 p:YdW8 p=true ->p=YrC.
Proof.
destruct p;try discriminate;destruct o as[[[x|][y|]]|];try discriminate.
destruct l as[|e[|t l]];try discriminate;destruct e;try discriminate.
cbn[YdW8];intros P;apply bool_decide_spec in P as[-> ->];reflexivity.
Qed.
Definition YdWA p:=YdW8 p||YdVz p.
Definition YdWB f:=YdW6 f&&negb(bool_decide(f=strlit "track_ancestor_access")).
Definition YdWC f:=YdWB f||bool_decide(f=strlit "state_fresh_tx") ||returning_memory_reader 8 f.
Example contextual_prefix_checked:contextual_prefix_check YdWA(Yvu(strlit "txroot"))YdWC YaO=true.
Proof. vm_compute;reflexivity. Qed.
End QQv.
Module Qah9.
Import QaS0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgr QJ Qaf QG QgD QT QN QU Qdh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZ6.
Import SourceSemantics.
Import QaX7 Qae Qah QaYr Qaa Qgr Qag QafP QafQ Qef QeL Qafk Qac QQ.
Import extra.
Lemma YdWD input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->Ya h(strlit "si")si ->memory h si=Word pl ->exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs.
Proof.
intros D start Site Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(YcoO input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(YcwO input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &Bs&Before).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
exists bs;split;[rewrite G;exact Bs|lia].
Qed.
Import Qay.
Theorem YdWE input ctxt s0 k en fin ret rows si0 pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->reached Ygo en YNj rows ->FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0) ->exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n(pl0+n2w 56)%w+8<=w2n bs/\w2n bs+80<=w2n arr0/\w2n(YD bs)+64<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQf start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yoy h _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdWD input ctxt s0 k h si pl D To Si Obj)as(bs&Block&RecordLow).
destruct(YdR8 true _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst&arr&R&W&Hd&Up&_).
rewrite Array in W;injection W as<-.
destruct Table as(bs1&tab&B&_&_&Gap&Fit&_);rewrite Block in B;injection B as<-.
destruct(Ycwt input ctxt s0 k h D To)as(bs2&hp&Name&Heap&KeyEnd&_).
rewrite Block in Name;injection Name as<-.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists bs;split;[|rewrite Yo by(pose proof(w2n_lt bs);lia);lia].
rewrite(Yap _ _(proj1 Qgr.block_pointer_after_init)(Ygo,_) (proj1 Me)eq_refl _ _ Run);exact Block.
Qed.
End Qah9.
Module QahA.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qaq QbY QaX Qafd Qafm QG Qb7 Qaf Qg5 QY Qah Qafc.
Import SourceSemantics.
Import Qafs Qaft Qafu Qafv Qafw Qag1 Qah9 Qag Qgr QaM Qay.
Theorem YdWF input ctxt s0 k block site caller args pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl0 ->FLOOKUP(globals caller)YYQ=Some(ValWord arr0) ->exists bs,FLOOKUP(globals block)(strlit "bs")=Some(ValWord bs) /\ w2n(pl0+n2w 56)%w+8<=w2n bs/\ w2n bs+80<=w2n arr0/\w2n(YD bs)+64<=w2n arr0.
Proof.
intros D start Sites At Path Here Local Published;pose proof(Yaa _ _ _ _ Path)as Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdRe start block M At)as(before&A&Edge).
destruct(YdRY start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(YdRC input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&Num&Bound&Front&Room&Cap&Order&Table&Bs&Heap&Values&Payload).
assert(Ptr:FLOOKUP(globals caller)YYQ=FLOOKUP(globals rows)YYQ)by(exact(YdQy en rows caller h fin ret site(YJ _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si&pl&initial&Si&Obj&Count&FrontCell&Fits&Digit&InitialFloor&FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(YdRU input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YdRW input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig&SiDigit&SiFront&SiFit&SiFloor&SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(YdRU input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in*;rewrite(YdRd _ resumed before(YJ _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite<-SiCall;exact Si. }
pose proof(YdRZ before block si(YJ _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YdRq block caller site args si pl SiBlock PtrBlock Path Here)as L.
unfold Ya in L,Local;rewrite L in Local;injection Local as<-.
rewrite Ptr,Addr in Published;injection Published as<-.
destruct(YdWE input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as(bs&Record&Before&After).
exists bs;split;[|exact(conj Before After)].
destruct(Yai _ _(proj1 Qgr.block_pointer_after_init)constructor_tail resumed _ before(YJ _ _(proj1 M)_ _ Resume)eq_refl To)as(_&Const).
assert(Rec:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(rewrite Const;exact Record).
inversion Edge;subst;exact Rec.
Qed.
End QahA.
Module QahB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaP Qafc QY QJ Qaq SiteTracker QbY Qb7 QG QaS QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 QSc Qaf QY QeL QT Qag1 QaP Qah1 Qah2 Qah3 Qsw QaM QnM Qag3 Qah4 Qah5 Qah0 QafW.
Definition YdWG {F}(start:state 64 F):=forall block t s site caller args bo pl arr n mark,reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->reached Yi8 block YaO t ->caller_path(Yvu(strlit "txroot"))tx_root_allocation s YaO t ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3A 2 ->Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)YYQ=Some(ValWord arr) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaK(w2n bo+88)(globals t) ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(YdRr pl arr mark n)mark ->holds(YdRr pl arr mark n)(memory t) ->holds(YdRr pl arr mark n)(memory s).
Theorem YdWH input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->YdVn start ->YdWG start ->Y7Q start.
Proof.
intros D start Sites Values Prefix.
apply(YdVq input ctxt s0 k D Sites Values).
intros block site caller args ls At Path Here Enter Which.
apply(YdVy input ctxt s0 k block site caller args ls D Sites At Path Here Which Enter).
intros t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held.
destruct(YtP(Yvu(strlit "txroot"))(strlit "build_mpt_indexed")YaO tx_root_allocation t caller site args eq_refl Tail Here)as(s&Cut&Rest).
pose proof(Yaa _ _ _ _(YAH _ _ _ _ _ Cut))as Step.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as AtT;pose proof(reached_trans _ _ _ _ _ _ AtT Step)as AtS.
destruct(YdVs start s caller site args Cs AtS Rest Here Which)as(owner&Owner&Local).
destruct(YdVw t s(w2n bo+88) (YJ _ _ Cs _ _ AtT)Floor Step)as(hp&H&Low&Cap).
pose proof(Prefix block t s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held)as F0.
destruct(YdVu input ctxt s0 k block site caller args pl D Sites At Path Here Pl)as(Front&Key).
apply(YdVr input ctxt s0 k owner s site caller args hp(YdRr pl arr mark n)D Sites Values Owner Local Rest Here Which H Cap);[|exact F0].
intros a Cell;destruct(YdVv start pl arr mark n Front Key Fits Room a Cell)as(F&K&Old).
split;[exact F|split;[exact K|lia]].
Qed.
End QahB.
Module QahC.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL.
Import Q1Y QaP QaXO Qn4.
Theorem YdWI {F}(s t:state 64 F)tx hp fp sp a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(YEB,s)=(None,t) ->exists next,YaI t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YEB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtJ.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBt _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YI _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCi bound last _ _ _ _ Mb Pm O Tb Fit Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(Ycpg bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
End QahC.
Module QahD.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaD QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL.
Import Q9A Q9T Q1Y QaP Q0v QaXO QahC QaXR QaO.
Lemma YdWJ {F}(s t:state 64 F)key(tag:word 64)body:evaluate(If(Cmp asm.Equal(Var Local key)(Const tag))body Skip,s)=(None,t) ->Ya s key tag \/t=s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)key)as[[[w]| |]|]eqn:K;try discriminate E.
destruct(classical_dec(w=tag))as[->|Diff];[left;exact K|right].
cbn[ValWord asm.word_cmp]in E;destruct(bool_decide(w=tag))eqn:Eq in E;[apply bool_decide_spec in Eq;contradiction|].
change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
Lemma YdWK {F}(s t:state 64 F)auth tx a hp fp sp:mapped s ->Ya s(strlit "tx")tx ->YaI s hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate((if auth:bool then YXF else YQl),s)=(None,t) ->exists next,YaI t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,i<400 ->a<>(tx+n2w i)%w)by(intros;apply Ycpf;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
destruct auth.
- destruct(YdWJ s t(strlit "t")(n2w 4)YbCC Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YbD0 s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(YdWJ s t(strlit "t")(n2w 3)(match YQl with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(Ycpr s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem YdWL {F}(s t:state 64 F)tx hp fp sp a rv:mapped s ->Ya s(strlit "tx")tx ->YaI s hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(Seq YEB after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaE YEB after_access s t rv eq_refl Run)as(u&Acc&Rest).
destruct(YdWI s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1&P1&O1&G1&E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YEB eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YI _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaE YQl(Seq YXF YbCF)u t rv eq_refl Rest)as(v&Blob&R2).
destruct(YdWK u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2&P2&O2&G2&E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YQl eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YI _ u v _ Blob Mu)as Mv.
destruct(YaE YXF YbCF v t rv eq_refl R2)as(z&Auth&Sign).
destruct(YdWK v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3&P3&O3&G3&E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YXF eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(YbCZ z t tx rv a ltac:(intros;apply Ycpf;[pose proof(w2n_lt hp);lia|exact Low|lia]) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_&E4).
now rewrite E4,E3,E2,E1.
Qed.
End QahD.
Module QahE.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaD QQ QfB Qaj QcZ Qba.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q6K Q7Z QWD Qa6 Qgn QhT QfR Qar Q6b QtJ QbL Q9A Q1Y QAj Qbo Qmz QaXU QahD Qcx.
Import alignment.
Lemma YdWM {F} mark target(u s:state 64 F)p tx hp fp sp a:caller_path mark target u p s -> @Ycpx F(before_mark mark p) ->mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx Al Fit Low;destruct(YfM _ _ _ _ _ Path)as(z&Run&Same).
rewrite<-(f_equal fst Same:memory z=memory u);exact(proj2(Check _ _ _ _ _ _ M P O Tx Al Fit Run)a Low).
Qed.
Example decoder_before_alloc_check:Ymw no_reads(before_mark(Yfv "tx")Yz2)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdWN {F}(s t:state 64 F)base frame scratch cell rv:mapped s ->YaI s base frame scratch ->YbA base frame scratch ->w2n cell+8<=w2n base ->evaluate(Yz2,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M Pin Oin Low E;assert(Arenas:YZ s)by(exists base,frame,scratch;auto);destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(Yhd _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(Ysl _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbJ _ _ _ _ R1);apply M]).
destruct(Yzj _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAC _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&CleanAlloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhd _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbJ _ _ _ _ Rb);apply M]).
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDX _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yzj _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbBT=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBj(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2&CleanSlice&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(Yhd _ _ _ _ after_slices_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbDX _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yab h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
destruct(YaE YEB after_access pre last rv eq_refl End)as(post&Arm&Rest).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(Ysl _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ysl _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
  destruct(Ybc _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybc _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct(YfM _ _ _ _ _ Path1)as(zero&Run0&Same0).
pose proof(Ygp _(@YhH F)_ decoder_before_alloc_check _ _ _(proj1 M)Run0)as SameStart.
pose proof(eq_trans(eq_sym Same0)SameStart)as PreAlloc.
assert(Base:tx=base)by(pose proof(proj1 P)as H;rewrite(f_equal snd PreAlloc:globals a=globals s)in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;pose proof(proj1 Pin)as J;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in J;rewrite J in H;injection H;auto).
assert(LowTx:w2n cell+8<=w2n tx)by(now rewrite Base).
assert(Al:aligned 3 tx)by(unfold YbA in O;tauto).
assert(Bound:w2n tx+400<=w2n h)by(change(w2n(n2w 400:word 64))with 400 in Room;rewrite Hh;exact Room).
assert(T2:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
change(w2n(n2w 400:word 64))with 400 in Room.
pose proof(YdWM _ _ _ _ _ _ _ _ _ cell Path2(@Ycq0 F)M1 P1 O1 T1 Al Room LowTx)as Header.
pose proof(YdWM _ _ _ _ _ _ _ _ _ cell Path3(@Ycq7 F)M2 P2 O2 T2 Al ltac:(eapply N.le_trans;[exact Bound|];eapply N.le_trans;[|exact SliceRoom];lia)LowTx)as Fields.
pose proof(YdWL _ _ _ _ _ _ cell _ Mp Tp P3 O3 Before LowTx End)as Suffix.
rewrite(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last),Suffix,Fields.
change(memory mid cell=memory s cell).
rewrite(proj2(proj2 CleanSlice)cell ltac:(lia));change(memory b cell=memory s cell);rewrite Header.
change(memory allocated cell=memory s cell);rewrite CleanAlloc;exact(f_equal(fun g=>fst g cell)PreAlloc).
Qed.
Theorem YdWO {F}(s t:state 64 F)hp fp sp a rv:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n a+8<=w2n hp ->evaluate(Ym9,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M P O Low Run.
destruct(YbDY s t rv M Run)as(en&last&Body&Me&Enter&Exit).
assert(Pe:YaI en hp fp sp)by(unfold YaI;rewrite(f_equal snd Enter:globals en=globals s);exact P).
rewrite(f_equal fst Exit:memory t=memory last),(YdWN en last hp fp sp a rv Me Pe O Low Body).
exact(f_equal(fun g=>fst g a)Enter).
Qed.
End QahE.
Module QahF.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah4 Qb8 QG QN QT QJ Qaf SiteTracker Qac QQ Qb7 QcE Qci QaS QaP Qae Qc7 Qe9 Qav Qab Qaw Qah QiP QfT Qar Qdo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE.
Local Definition YdWP(p:prog 64):=match p with|Dec tx _(Const _) (Dec rc _(Const _)_)=>bool_decide(tx=strlit "tx" /\rc=strlit "rc") |_=>false end.
Local Example tx_decode_exclusions:forallb(YaF YdWP YmW)(functions guestAst)=true/\ forallb(YaF YdWP YjX)(functions guestAst)=true/\ forallb(YaF YdWP Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdWQ input ctxt s0 k root b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YD7 root=true ->Yg7 start ->reached QG.entry_call start root b ->YaK low(globals b) ->reached root b(Yh guestFn_decode_transaction)s -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yh guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Tracks Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(Yf6 _ M Base(Yf7 _(proj1 M)Sites))as(Prior&Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct tx_decode_exclusions as(A&I&W).
assert(Arenas:YZ s).
{ refine(Yli YdWP start s(Yh guestFn_decode_transaction)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp&fp&sp&Ptr&O).
destruct(YpQ YdWP root b s(Yh guestFn_decode_transaction)low W C Tracks Floor Site eq_refl)as(mark&Hp&Bound).
pose proof(proj1 Ptr)as H;change(Yn s hp)in H;unfold Yn in H;rewrite Hp in H;injection H as<-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
exact(YdWO s t mark fp sp a ret(path_mapped _ _ _ _ M R)Ptr O ltac:(lia)Run).
Qed.
Theorem YdWR input ctxt s0 k b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YaO b ->YaK low(globals b) ->reached YaO b(Yh guestFn_decode_transaction)s -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yh guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start;exact(YdWQ input ctxt s0 k YaO b s t low frame ret D Qah4.beacon_tracks_floor).
Qed.
End QahF.
Module QahG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaP QJ SiteTracker QbY QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 QeL QT QaP QaM QQv QahA.
Definition YdWS f:=YdWB f&&negb(bool_decide(f=strlit "decode_transaction")).
End QahG.
Module QUM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY QaR QT.
Open Scope N_scope.
Import QJ Qfm.
Definition YPS {F}(s:state 64 F)tx rc mark i:=Yol s tx mark i/\Yol s rc mark i.
End QUM.
Module QahH.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import QaP QaX.
Import QtJ ProtectedGlobal.
Import QbY.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End QahH.
Module QahI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QbI QkC Qaq Qch.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qch Qaq QbI Qav Qfe.
Import alignment.
Import QaS Qpa Qdr Qfj.
Import Qc7 QkC QbY.
Theorem YdWT {F}(s t:state 64 F)low:let p:=QbY.YdI in code s=Yi ->YaK low(globals s) ->evaluate(p,s)=(None,t) ->YaK low(globals t).
Proof.
intros p C Init E.
assert(Marks:check_marks[]p=true)by reflexivity.
assert(Pure:Yg5 p=true)by reflexivity.
assert(No:excludes_site YmI YmR p=true)by reflexivity.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:Ybdu p s low 0).
{ apply(Ybdx p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(Ybdq p s lower(Ylf low)C(Y2o p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybdn p s 0(Ylf low)C(Y2o p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Lemma YdWU {F}(s t:state 64 F)ds js low:block_transactions s t ds js ->code s=Yi ->YaK low(globals s) ->YaK low(globals t).
Proof.
intros Trace;induction Trace;intros C Floor;[exact Floor|].
apply IHTrace;[change(code u=Yi);rewrite(evaluate_code_invariant _ _ _ _ H0);exact C|].
exact(YdWT(dec_clock s)u low C Floor H0).
Qed.
End QahI.
Module QahJ.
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
Import QaN.
Import asm.
Import Qam QaI Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB QG QkC QiP QBW Qtb QzD QaJ.
Import FrameIterationWork Qa4.
Import QBy Qai Qci Qae Qcb QnM QbY QaXK Qac QaX QbH QGu QaI QaN QU Qam Qa2 QZ Qdc QhT QPK.
Theorem YdWV {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yul u ->lower<=clock u ->exists bo array n top,Ya u(strlit "ntx")n/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ memaddrs u(bo+n2w 24)%w/\Yl u bo 24=panSem.Word array/\ w2n bo+88<=w2n array/\w2n array+w2n(YHN n)<=w2n top/\Yn u top/\w2n top<=w2n Yy/\array=Yab bo(n2w 88).
Proof.
intros M B Stand Pair Site Time.
destruct(YeW _ _ _ _ start u block_array_path(proj1 M)Site)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&q3&c& [= <-] &Ec&q4&d& [= <-] &Ed&_& <-).
assert(PriorTime:lower<=clock s).
{ pose proof(YBD _ _ _ _ Ea)as A;pose proof(YBD _ _ _ _ Eb)as B1;pose proof(YBD _ _ _ _ Ec)as C1;pose proof(YBD _ _ _ _ Ed)as D1;lia. }
assert(Arenas:YZ s).
{ refine(Yli Yim start s Yas lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin PriorTime).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O);pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtK,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yqw,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Gap).
assert(G:globals b=globals a)by(apply(YcpM a b bo(proj1(YI _ _ _ _ Alloc Ms))Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(Yab bo(n2w 88)));lia|exact Clear]).
set(array:=Yab bo(n2w 88))in*.
assert(Pb:YaI b array fp sp)by(unfold YaI;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Clear(YI _ _ _ _ Alloc Ms))).
destruct(Yl0[seq_second]YcpN _ _ _ _ _ Yul b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Run& ->).
destruct(YcpC b vs Args)as(n&Ntx& ->);set(top:=Yab array(YHN n)).
rewrite(proj1 Mb)in L;destruct(YAC _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> &Space&Pm&Om&Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qa2.YbK(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in*.
assert(Wrote:evaluate(YcpB,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbQ bound d _(loc "txs")_ array(YdJ bound _ _ 24 Gb)V Wrote)as(D&Value&_).
destruct(Ybm _ _ _ _ Wrote)as(Ld&Gd).
exists bo,array,n,top;split;[unfold Ya;rewrite Ld;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold Yn;rewrite Gd;exact(proj1 Pm)|split;[exact(proj1(proj2 Om))|reflexivity]]]]]]].
Qed.
End QahJ.
Module QahK.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qav QaW.
Import words.
Import Qc7 Qbv Qcb Qbg QaW QgF Qai Qad QQ Qav QaJ Qbp QiP QB1 Qgi Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QUW QZ Qaa Qag QaN QaI Qam Qbe.
Definition YdWW(receipt:bool):N:=if receipt then 72 else 40.
Definition YdWX receipt:=Store(YfH(strlit "bo")(YdWW receipt))(Var Local(YdVZ receipt)).
Definition YdWY(p:prog 64):=match p with DecCall _ _ _ _(Seq w _) =>Some w|_=>None end.
Example vector_publication_syntax:forall receipt,map YdWY(YeM(YdVb receipt)QG.entry_call)=[Some(YdWX receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Example vector_observer_checked:forall receipt tail,let mark:=YdVb receipt in let site:=DecCall(YdVZ receipt)One(strlit "lst_new")YdVa tail in forallb(cut_entry Yim mark Yv3)(functions guestAst)=true/\ Yfu Yim mark Yv3 QG.entry_call=true/\ Yfu Yim mark Yv3 site=false/\ forallb(YaF mark Qc7.writer_family)(functions guestAst)=true/\ excludes_site mark Qc7.writer_family YtK=true/\ forallb(YaF mark YQp)(functions guestAst)=true/\excludes_site mark YQp Yqw=true/\ mark Yas=false/\mark(Seq Yqw YsO)=false/\mark site=true.
Proof. intros[]tail;vm_compute;repeat split;reflexivity. Qed.
Definition YdWZ(p:prog 64):=match p with DecCall _ _ _ _(Seq _ q)=>Some q|_=>None end.
Definition YdWa receipt:=match YeM(YdVb receipt)QG.entry_call with|p::_=>match YdWZ p with Some q=>q|None=>Skip end|_=>Skip end.
Example vector_return_unique:forall receipt,map YdWZ(YeM(YdVb receipt)QG.entry_call)=[Some(YdWa receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Local Opaque YdWa guestAst Yi Ybe YeM.
Import QaS.
Theorem YdWb {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybe en ->lower<=clock en ->exists rest t bo l data hp,rest=YdWa receipt/\ reached QG.entry_call start rest t/\reached rest t Ybe en/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaK(w2n data+128)(globals t) /\ Yl t bo(YdWW receipt)=panSem.Word l/\Yfa t l data 0 16/\ w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp/\data=Yab l(n2w 24).
Proof.
intros M Base Prior Saved Visit Time.
destruct(YdVh receipt start en lower M Base Prior Saved Visit Time)as(tail&s&ret&l&data&hp&Seen&Run&Ptr&Root&Words&Header&Room&Heap&Path).
set(caller:=set_var(YdVZ receipt)(ValWord l)(set_locals(locals s)ret))in*.
assert(Ts:lower<=clock s).
{ pose proof(Yay _ _ _ _ Path)as P;change(clock en<=clock ret)in P;pose proof(evaluate_clock _ _ _ _ Run)as R;change(clock ret<=clock s-1)in R;lia. }
destruct(YdIj _ _ start s lower(vector_observer_checked receipt tail)M Base Prior Saved Seen Ts)as(bo&h&Bo&H&Old).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
assert(C:=YJ _ _(proj1 M)_ _ Seen).
assert(Bc:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo));rewrite(Yap _ _(proj1 block_output_name_checked) (Yh guestFn_lst_new,YdVf s)C eq_refl _ _ Run);exact Bo. }
assert(Mark:YdVb receipt(DecCall(YdVZ receipt)One(strlit "lst_new")YdVa tail)=true)by(destruct receipt;reflexivity).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Mark)as Member.
pose proof(in_map YdWZ _ _ Member)as Which;rewrite vector_return_unique in Which.
apply(in_map YdWY)in Member;rewrite vector_publication_syntax in Member.
destruct Member as[Eq|[]];destruct tail;try discriminate Eq;cbn[YdWY]in Eq;injection Eq as<-.
pose proof(YJ _ _(proj1 M)_ _ Root)as Cc.
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Last)];[discriminate E|];inversion Edge;subst.
- destruct block_output_dominates_messages as(_&_&_&_&Writers&_&Yes).
assert(No:excludes_site Y36 Qc7.writer_family(YdWX receipt)=true)by(destruct receipt;reflexivity).
pose proof(YaU _ _ Writers _ _ _ _ Cc No Last);congruence.
- destruct(YbQ caller t(YfH(strlit "bo")(YdWW receipt))(Var Local(YdVZ receipt))_ l(YdJ _ _ _ _ Bc)(YaT _ _ _)H4)as(_&Cell&Keep).
assert(Canonical:data=Yab l(n2w 24)).
{ destruct(YdJa(YdVf s)ret l(ValWord l)C Ptr(proj2 Old)Run)as(cap&_&_&_&W&_).
destruct Words as(W0&_);rewrite W0 in W;now injection W. }
exists q,t,bo,l,data,hp.
split;[destruct Which as[Eq|[]];injection Eq;auto|].
split;[eapply reached_child;eassumption|split;[exact Last|]].
pose proof(proj2(Ybm _ _ _ _ H4))as G.
split;[rewrite G;exact Bc|].
assert(Fund:YaK(w2n data+128)(globals ret)).
{ destruct(YdJZ(YdVf s)ret l(ValWord l)C Ptr(proj2 Old)Run)as(esz&cap&Esz&Cap&Next&Space&_&_&W&_).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as<-;injection Cap as<-.
destruct Words as(W0&_);rewrite W0 in W;injection W as ->.
eexists;split;[exact Next|exact Space]. }
split;[rewrite G;exact Fund|split;[exact Cell|]].
split;[|tauto].
assert(Off:YdWW receipt<=72)by(destruct receipt;cbn;lia).
change(w2n data+128<=w2n hp<=2952790016)in Room.
destruct Words as(W0&W8&W16);unfold Yfa,Yl in*.
repeat split;rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite !Yo in Clash by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QahK.
Module QahL.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG Qav.
Import words.
Import Qc7 Qbv Qcb QgF Qai QQ Qav Qac QbH QaJ Qbp QiP.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QUW QZ Qam Qag QMB QaY3 QaS QaP QY QaD Qdz Qaa QaN.
Local Opaque guestAst Yi Ybe.
Definition YdWc:=YavG "bal_init" YsO.
Definition YdWd {F}(s:state 64 F)bo arr:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaK(w2n bo+88)(globals s) /\ Yl s bo 32=panSem.Word arr.
Definition YdWe p:=forall F(s en:state 64 F)bo arr,mapped s ->YdWd s bo arr ->reached p s Ybe en ->exists t,reached p s YdWc t/\reached YdWc t Ybe en/\YdWd t bo arr.
Lemma YdWf:YdWe YdWc.
Proof. intros F s en bo arr M L R;exists s;split;[constructor|auto]. Qed.
Lemma YdWg off e q:32<off<88 ->YdWe q ->YdWe(Seq(Store(YfH(strlit "bo")off)e)q).
Proof.
intros O Next F s en bo arr M(Bo&Floor&Cell)Path.
destruct block_output_dominates_messages as(_&_&_&_&Ex&_&Yes).
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(p&u&Edge&Tail)];[rewrite<-E in Yes;discriminate Yes|];inversion Edge;subst.
- pose proof(YaU _ _ Ex _ _ _ _(proj1 M) (eq_refl:excludes_site Y36 Qc7.writer_family(Store(YfH(strlit "bo")off)e)=true)Tail);congruence.
- lazymatch goal with W:evaluate(Store _ _,_)=(None,_)|-_=>pose proof(proj2(Ybm _ _ _ _ W))as G;pose proof(Ys6 s u(YfH(strlit "bo")off)e _(w2n bo+off)M(YdJ s _ _ _ Bo))as Keep;pose proof(YI _ _ _ _ W M)as Mu end.
assert(Space:w2n bo+88<dimword 64)by(destruct Floor as(h&H&Bounds);pose proof(w2n_lt h);lia).
assert(Ready:YdWd u bo arr).
{ split;[now rewrite G|split;[now rewrite G|]]. unfold Yl in*.
rewrite Keep;try assumption;rewrite Yo by lia;lia. }
destruct(Next F u en bo arr Mu Ready Tail)as(t&A&Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact A]|exact Rest].
Qed.
Lemma YdWh k key sh args q:YdVd(YPp k)=true ->YdWe q ->YdWe(DecCall key sh(YPp k)args q).
Proof.
intros A Next F s en bo arr M(Bo&Floor&Cell)Path.
destruct(block_list_cuts false)as(_&_&_&_&Ex&_).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Yes).
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(p&u&Edge&Tail)];[rewrite<-E in Yes;discriminate Yes|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Ex _ _ _ _ _ _(proj1 M)H A)as No end.
pose proof(YaU _ _ Ex _ _ _ _(YfB _ _ _ _(proj1 M)Edge)No Tail);congruence.
- set(frame:=Yja(bo+n2w 32)%w(panSem.Word arr)).
assert(Owned:forall a,cells frame a ->w2n a+8<=w2n bo+88).
{ intros a ->;rewrite Yo;[lia|destruct Floor as(h&_&Space);pose proof(w2n_lt h);lia]. }
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st)=(Some(panSem.Return _),_)|-_=>destruct(YctM k _ _ _ _ _ _ _ _ frame M H Floor Owned Cell W)as(Floor' &Cell');pose proof(YI _ _ _ _ W M)as Mu;pose proof(YBv _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)H ltac:(destruct k;reflexivity))as Allowed;pose proof(Yap _ _(proj1 block_output_name_checked) (pr,st) (proj1 M)Allowed _ _ W)as G end.
lazymatch type of Tail with reached _ ?caller _ _=>assert(Ready:YdWd caller bo arr)by(split;[cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Cell')]);destruct(Next F caller en bo arr Mu Ready Tail)as(t&At&Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|exact Rest].
Qed.
Theorem YdWi:YdWe Y5a.
Proof.
repeat first[apply YdWf|apply YdWg;[cbn;lia|]|apply(YdWh BlockAllocate);[reflexivity|]|apply(YdWh BlockList);[reflexivity|]].
Qed.
Import QahK.
Definition YdWj:=match Y5a with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YdWk {F}(start t en:state 64 F)lower bo arr:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Y5a t ->reached Y5a t Ybe en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->Yl t bo 32=panSem.Word arr ->exists ready,reached QG.entry_call start YdWc ready/\reached YdWc ready Ybe en/\ YdWd ready bo arr.
Proof.
intros M B Prior Saved Root Path Time Bo Cell.
destruct(YdIj _ _ start t lower(vector_observer_checked false YdWj)M B Prior Saved Root ltac:(pose proof(Yay _ _ _ _ Path);lia))as(b&hp&Name&Heap&Room).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mt) (eq_refl:keeps_key(strlit "bo")Yn6 Y5a=true)Path))as Same.
rewrite Same,Name in Bo;injection Bo as<-.
assert(Ready:YdWd t b arr)by(split;[exact Name|split;[exists hp;auto|exact Cell]]).
destruct(YdWi F t en b arr Mt Ready Path)as(z&At&Rest).
exists z;split;[eapply reached_trans;eassumption|exact Rest].
Qed.
End QahL.
Module Qre.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG Qav.
Import words.
Import Qc7 Qbv QgF QQ Qav Qac Qbp QiP.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qag QaY3 QaS QaP QaD Qaa.
Local Opaque guestAst Yi Ybe.
Import QahL QaA.
Definition Ylt:=YavG "process_unchecked_system_transaction" YdWc.
Definition YdWl:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Definition builder_family f:=existsb(fun k=>bool_decide(f=k))(map strlit["bal_init";"htab_new";"alloc";"memzero";"trap_with"]).
Example receipt_builder_checks:YdWc=Seq YdWl(Seq Skip Ylt) /\ forallb(YaF Y36 builder_family)(functions guestAst)=true/\ excludes_site Y36 builder_family YdWl=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdWm {F}(s:state 64 F)bo low frame:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaK low(globals s) /\holds frame(memory s).
Lemma YdWn {F} k key args(s t:state 64 F)bo low frame: (forall x,cells frame x ->w2n x+8<=low) ->key<>strlit "bo" ->key<>strlit "heap_ptr" ->mapped s ->YdWm s bo low frame ->evaluate(panLang.Call(Some(Some(Global,key),None))(YPp k)args,s)=(None,t) ->YdWm t bo low frame.
Proof.
intros Owned Nb Nh M(Bo&Floor&Cell)Exec;rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate Exec].
destruct(lookup_code(code s)(YPp k)vs)as[[pc[ls rt]]|]eqn:L;[|discriminate Exec].
destruct(clock s=?0)eqn:Tick;[discriminate Exec|];rewrite fix_clock_evaluate in Exec.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Run;[destruct r|];try discriminate Exec.
destruct(negb _)in Exec;[discriminate Exec|];destruct(is_valid_value _ _ _ _)in Exec;[|discriminate Exec].
injection Exec as<-.
assert(C:QJ.entry_call s(YPp k)args pc ls rt)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YctM k s mid args pc ls rt _ _ frame M C Floor Owned Cell Run)as((hp&Heap&Room) &Kept).
pose proof(YBv _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)C ltac:(destruct k;reflexivity))as Ok.
pose proof(Yap _ _(proj1 block_output_name_checked) (pc,set_locals ls(dec_clock s)) (proj1 M)Ok _ _ Run)as G.
split;[|split;[exists hp;split;[|exact Room]|exact Kept]];cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[congruence|rewrite G;exact Bo|congruence|exact Heap].
Qed.
Definition YdWo(p:prog 64):=forall F(s t:state 64 F)bo low frame ret, (forall x,cells frame x ->w2n x+8<=low) ->mapped s ->YdWm s bo low frame ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YdWm t bo low frame.
Lemma YdWp k key args q:key<>strlit "bo" ->key<>strlit "heap_ptr" ->YdWo q ->YdWo(Seq(panLang.Call(Some(Some(Global,key),None))(YPp k)args)q).
Proof.
intros Nb Nh More F s t bo low frame ret Owned M L R;destruct(YaE(panLang.Call(Some(Some(Global,key),None))(YPp k)args)q s t ret eq_refl R)as(u&W&Tail).
exact(More F u t bo low frame ret Owned(YI _ _ _ _ W M)(YdWn k key args s u bo low frame Owned Nb Nh M L W)Tail).
Qed.
Lemma YdWq:YdWo(Seq(Assign Global(strlit "bal_index")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros F s t bo low frame ret Owned M(B& (hp&H&Room) &W)E.
destruct(YaE(Assign Global(strlit "bal_index")(Const(n2w 0)))_ s t ret eq_refl E)as(u&Put&R).
rewrite evaluate_eqn in Put;cbn[evaluate_body eval]in Put;destruct(is_valid_value _ _ _ _)in Put;[injection Put as<-|discriminate Put].
rewrite evaluate_eqn in R;injection R as _<-.
split;[|split;[exists hp;split;[|exact Room]|exact W]].
all:cbn[set_kvar set_global set_globals globals set_locals];try rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem YdWr:YdWo(Yh guestFn_bal_init).
Proof.
repeat first[apply YdWq|apply(YdWp BlockHashTable);[discriminate|discriminate|]|apply(YdWp BlockAllocate);[discriminate|discriminate|]].
Qed.
Theorem YdWs {F}(start z en:state 64 F)bo low frame: (forall a,cells frame a ->w2n a+8<=low) ->mapped start ->reached QG.entry_call start YdWc z ->reached YdWc z Ybe en ->YdWm z bo low frame ->exists t,reached QG.entry_call start Ylt t/\reached Ylt t Ybe en/\ YdWm t bo low frame.
Proof.
intros Owned M Root Path Ready;destruct receipt_builder_checks as(Syntax&Ex&No).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Mark).
pose proof(path_mapped _ _ _ _ M Root)as Mz.
rewrite Syntax in Root,Path.
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
{ pose proof(YaU _ _ Ex _ _ _ _(proj1 Mz)No Tail);congruence. }
match goal with W:evaluate(YdWl,_)=(None,?st) |- _=>pose proof(YI _ _ _ _ W Mz)as Mt;assert(Rt:YdWm st bo low frame)end.
{ match goal with W:evaluate(YdWl,_)=(None,_)|-_=>destruct(YbM _ _ _ _ _ W Logic.I)as(vs&pc&ls&rt&rv&mid&_&L&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mz),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdWr F(set_locals ls(dec_clock z))mid bo low frame rv Owned Mz Ready Run). }
assert(RootT:reached QG.entry_call start(Seq Skip Ylt)t)by(eapply reached_child;[exact Root|exact Edge]).
destruct(Ya5 _ _ _ _ Tail)as[(E&_)|(q&u&Step&Last)].
{ pose proof(f_equal Y36 E)as Bad;change(false=true)in Bad;discriminate Bad. }
inversion Step;subst.
{ pose proof(YaU _ _ Ex _ _ _ _(proj1 Mt)(eq_refl:excludes_site Y36 builder_family Skip=true)Last);congruence. }
match goal with W:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in W;injection W as<- end.
exists t;split;[eapply reached_child;[exact RootT|exact Step]|auto].
Qed.
Theorem YdWt {F}(start z en:state 64 F)bo arr:mapped start ->reached QG.entry_call start YdWc z ->reached YdWc z Ybe en ->YdWd z bo arr ->exists t,reached QG.entry_call start Ylt t/\reached Ylt t Ybe en/\ YdWd t bo arr.
Proof.
intros M R Path Ready;apply(YdWs start z en bo(w2n bo+88)(Yja(bo+n2w 32)%w(panSem.Word arr)));try assumption.
intros x ->;destruct Ready as(_& (h&_&S) &_);rewrite Yo;pose proof(w2n_lt h);lia.
Qed.
End Qre.
Module QIS.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav.
Section UniqueSite.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Definition YdWu(p:prog 64):bool:=match p with|Seq a b|If _ a b=>off a&&off b|While _ _=>false|Dec _ _ _ b=>off b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f&&off b|Call _ f _=>outside f|_=>true end.
Definition YdWv(p:prog 64):bool:=match p with|Seq a b=>off a||off b|While _ b=>off p|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f||off b|_=>true end.
Definition separated(p:prog 64):bool:=if mark p then YdWu p else YdWv p.
Hypothesis closed:forallb(YaF mark outside)(functions guestAst)=true.
Local Opaque guestAst Yi evaluate.
Lemma YdWw {F} p(s:state 64 F)q t:code s=Yi ->YdWu p=true ->child_run p s q t ->off q=true.
Proof.
intros C Q H;destruct H;cbn[YdWu]in Q.
- exact Q.
- exact(proj1(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- apply andb_true_iff in Q as[A B];destruct(negb _);assumption.
- apply(YeP mark outside closed _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];cbn[YdWu]in Q;try exact Q;exact(proj1(proj1(andb_true_iff _ _)Q)).
- apply(YeP mark outside closed _ _ _ _ _ _ C H);exact(proj1(proj1(andb_true_iff _ _)Q)).
- discriminate Q.
- discriminate Q.
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
Qed.
Lemma YdWx {F}(s:state 64 F)f args a x rt b y sh:QJ.entry_call s f args a x rt ->QJ.entry_call s f args b y sh ->a=b/\ x=y.
Proof. intros(v&V&L&_)(w&W&R&_);rewrite V in W;injection W as<-;rewrite L in R;now injection R. Qed.
Lemma YdWy {F} p(s:state 64 F)q t r u:code s=Yi ->YdWv p=true ->child_run p s q t ->child_run p s r u ->off q=false ->off r=false ->q=r/\t=u.
Proof.
intros C Safe A B;destruct A;inversion B;subst;cbn[YdWv]in Safe;intros Q R;try solve[split;congruence|apply orb_true_iff in Safe;intuition congruence].
all:try match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh|- _=>first[constr_eq E G;fail 1|destruct(YdWx _ _ _ _ _ _ _ _ _ E G)as[? ?];subst]end.
all:try solve[split;congruence].
all:try solve[apply orb_true_iff in Safe as[Name|Suffix];[match goal with E:QJ.entry_call _ _ _ ?b _ _,No:off ?b=false|- _=>pose proof(YeP mark outside closed _ _ _ _ _ _ C E Name);congruence end|congruence]].
1:rewrite H in H6;injection H6 as<-;split;reflexivity.
all:apply orb_true_iff in Safe as[Name|Suffix];try congruence.
all:match goal with E:QJ.entry_call _ _ _ ?b _ _,N:off ?b=false|- _=>assert(X:off b=true)by(eapply YeP;[exact closed|exact C|exact E|exact Name]);congruence end.
Qed.
End UniqueSite.
End QIS.
Module QP0.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ.
Import Qav QIS QaW QG Qbg.
Definition YJK(p:prog 64):=match p with|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "beacon_roots_address") |_=>false end.
Definition YZ9:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"]).
Example beacon_unique_check:forallb(YaF YJK YZ9)(functions guestAst)=true/\ YeM(fun p=>negb(separated YJK YZ9 p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
End QP0.
Module QahM.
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
Import QaN.
Import asm.
Import Qam Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QG QkC QiP QBW Qtb QzD QaJ.
Import FrameIterationWork Qa4.
Import QBy Qai QnM QbY Qac QaX QaN Qam QZ Qre QP0 QaY3 QaP Qdz QeE Qag QgF QaZ Qaa Qdy.
Definition YdWz(p:prog 64):=forall F(s first:state 64 F)bo frame,mapped s ->(forall a,cells frame a ->w2n a+8<=w2n bo+32) ->YdWm s bo(w2n bo+88)frame ->caller_path YJK Ylt first p s ->YdWm first bo(w2n bo+88)frame.
Lemma YdX0 {F} mark target(t:state 64 F)p s:caller_path mark target t p s ->mark p=true ->s=t.
Proof. intro Path;destruct Path;congruence. Qed.
Lemma YdX1:YdWz Ylt.
Proof. intros F s first bo fr M Own Start Path;rewrite<-(YdX0 _ _ _ _ _ Path eq_refl);exact Start. Qed.
Lemma YdX2 a b:YJK(Seq a b)=false -> (forall F(s t:state 64 F)bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->YdWm s bo(w2n bo+88)frame ->evaluate(a,s)=(None,t) ->YdWm t bo(w2n bo+88)frame) ->YdWz b ->YdWz(Seq a b).
Proof.
intros Off Safe Rest F s first bo fr M Own Live Path;inversion Path;subst;try congruence.
eapply Rest;[eapply YI;eassumption|exact Own|eapply Safe;eassumption|eassumption].
Qed.
Lemma YdX3 off e:32<=off<88 ->forall F(s t:state 64 F)bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->YdWm s bo(w2n bo+88)frame ->evaluate(panLang.Store(YfH(strlit "bo")off)e,s)=(None,t) ->YdWm t bo(w2n bo+88)frame.
Proof.
intros Offset F s t bo fr M Own(Bo&Floor&Held)Run;pose proof(proj2(Ybm _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]].
assert(Room:w2n bo+88<dimword 64)by(destruct Floor as(h&_&Gap);pose proof(w2n_lt h);lia).
apply(holds_local fr(memory s) (memory t));[|exact Held].
intros x X;apply(Ys6 s t(YfH(strlit "bo")off)e(bo+n2w off)%w(w2n bo+32)M(YdJ s _ _ _ Bo));[rewrite Yo by lia;lia|exact Run|pose proof(Own x X);lia].
Qed.
Lemma YdX4 k n sh args b:YdWz b ->YdWz(DecCall n sh(YPp k)args b).
Proof.
intros Next F s first bo fr M Own(Bo&Floor&Held)Way;inversion Way;subst;try discriminate.
lazymatch goal with Call:QJ.entry_call s _ _ ?pc ?ls ?rt,E:evaluate(?p,?en)=(Some(panSem.Return ?rv),?mid),W:caller_path _ _ _ b ?bound|- _=>destruct(YctM k s mid _ _ _ _ _ _ fr M Call Floor ltac:(intros x X;pose proof(Own x X);lia)Held E)as(Floor' &Held');pose proof(YBv _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)Call ltac:(destruct k;reflexivity))as Allowed;pose proof(Yap _ _(proj1 block_output_name_checked) (p,en) (proj1 M)Allowed _ _ E)as G;apply(Next F bound first bo fr(YI _ en _ _ E M)Own);[split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));now rewrite G|exact(conj Floor' Held')]|exact W]end.
Qed.
Lemma YdX5:forall F(s t:state 64 F)bo fr,mapped s ->(forall a,cells fr a ->w2n a+8<=w2n bo+32) ->YdWm s bo(w2n bo+88)fr ->evaluate(YdWl,s)=(None,t) ->YdWm t bo(w2n bo+88)fr.
Proof.
intros F s t bo fr M Own Live Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&_&L&E&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdWr F(set_locals ls(dec_clock s))mid bo(w2n bo+88)fr rv ltac:(intros x X;pose proof(Own x X);lia)M Live E).
Qed.
Theorem YdX6:YdWz Yul.
Proof.
repeat first[apply YdX1|apply(YdX4 BlockAllocate)|apply(YdX4 BlockList)|apply YdX2;[reflexivity|first[apply YdX3;cbn;lia|exact YdX5|intros F s t bo fr M Own Live Run;rewrite evaluate_eqn in Run;injection Run as<-;exact Live]|]].
Qed.
Import QahJ Qbx.
Definition YdX7:=spine_route YJK Yul.
Example array_to_beacon_checked:unique_route YdX7 YJK Yul Ylt/\ spine_check YdX7 YJK YJK Yul=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YdX8 {F}(start first:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ylt first ->lower<=clock first ->exists bo array,FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\memaddrs first(bo+n2w 24)%w/\ Yl first bo 24=panSem.Word array/\w2n bo+88<=w2n array<=w2n Yy/\array=Yab bo(n2w 88).
Proof.
intros M B U P At Cut;destruct array_to_beacon_checked as(Route&Scan).
destruct(YeW _ _ _ _ start first Route(proj1 M)At)as(pub&Pub&Path).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(YdH _ _ _ _ _ Path)as R.
pose proof(Yay _ _ _ _ R)as Time.
destruct(YdWV start pub lower M B U P Pub ltac:(lia))as(bo&arr&n&hp&_&G&D&Slot&Gap&Fit&H&Hi&Exact).
set(fr:=Yja(bo+n2w 24)%w(panSem.Word arr)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n bo+32)by(intros a ->;rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
assert(Ready:YdWm pub bo(w2n bo+88)fr).
{ split;[exact G|split;[exists hp;split;[exact H|lia]|exact Slot]]. }
destruct(YdX6 F pub first bo fr Mp Own Ready(YtA _ _ _ _ _ pub first Route Scan(proj1 Mp)Path))as(Bo&Floor&Cell).
exists bo,arr;split;[exact Bo|split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mp);exact D|split;[exact Cell|split;[lia|exact Exact]]]].
Qed.
End QahM.
Module QUv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah QPK QeL QnM QGu QJ SiteTracker QU QG QQ QN QT Qaw Qb7 Qad Qae Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbP Qcb Qvj QZ Qac Qan QaP.
Local Definition pending_publication(p:prog 64):=match p with|Seq(Store _(Var Local k))_=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:YqC pending_publication Yul.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdX9 input ctxt s0 k rows tx rc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YjN rows ->Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->exists bo,FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\memaddrs rows(bo+n2w 24)%w/\ Yl rows bo 24=Word tx/\w2n YG<=w2n bo/\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YkT _ _ _ _ _ unique_publication_parent(proj1 M)At eq_refl)as(u&Pub&Edge).
destruct(YcpO start u M Base Sites Pub)as(bo&arr&w&top& (init&Seen&Heap) &A&_&Bo&Dom&Slot&Gap&_).
destruct(YdIt start init Yas M Base eq_refl Seen)as(ptr&Hp&Low&_).
unfold Yn in Heap;rewrite Heap in Hp;injection Hp as<-.
assert(C:code u=Yi)by exact(YJ _ _(proj1 M)_ _ Pub).
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
unfold lookup_code in Look;rewrite C,YeA in Look;destruct(_&&_)%bool in Look;discriminate Look.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
destruct(YcpC u vs Args)as(n&N& ->).
destruct(Yoy u _ _ _ _ _ _ _ _ _ C YeA(ex_intro _ _(conj Args(conj Look Tick)))Args)as(Sh&Ls).
unfold lookup_code in Look;rewrite C,YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdX en z(YHN n)rv C ltac:(subst;reflexivity)E)as(old&Hp&Space&Cap& -> &Mem&G)end.
unfold Ya in Tx;cbn[set_var set_locals locals]in Tx;rewrite FLOOKUP_UPDATE,A in Tx;injection Tx as<-.
exists bo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;split;[exact Bo|].
split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2(path_mapped _ _ _ _ M Pub));exact Dom|].
unfold Yl in*;cbn[set_var set_locals memory];rewrite Mem;auto.
Qed.
End QUv.
Module QahN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import QZ QcR Qx4 Qam QaI QaN QU Qdc.
Open Scope N_scope.
Local Opaque evaluate.
Definition YdXA off high:exp 64:=Op asm.Add([Ybb(strlit "bo")off;Panop Mul[loc "index";panLang.Const(n2w 16)]]++(if high:bool then[panLang.Const(n2w 8)]else[])).
Definition YdXB off key high:prog 64:=Store(YdXA off high) (RField(if high:bool then 1 else 0)(Var Local key)).
Lemma YdXC {F}(s:state 64 F)bo arr idx off high:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->eval s(YdXA off high)=Some(ValWord(if high then(Ym7 arr idx+n2w 8)%w else Ym7 arr idx)).
Proof.
intros B D W I;pose proof(YMY s(YfH(strlit "bo")off)_ _(YdJ _ _ _ _ B)D W)as R.
change(eval s(Ybb(strlit "bo")off)=Some(ValWord arr))in R.
unfold YdXA;remember(Ybb(strlit "bo")off)as e in*.
destruct high;cbn[List.app eval OPT_MMAP loc];rewrite R,I.
- change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(arr+(idx*n2w 16+n2w 0))%w)=Some(ValWord(arr+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YdXD {F}(s u t:state 64 F)bo arr idx off key ptr len:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) -> (bo+n2w off)%w<>Ym7 arr idx ->evaluate(YdXB off key false,s)=(None,u) ->evaluate(YdXB off key true,u)=(None,t) ->let dst:=Ym7 arr idx in memory t dst=Word ptr/\memory t(dst+n2w 8)%w=Word len/\ forall a,a<>dst ->a<>(dst+n2w 8)%w ->memory t a=memory s a.
Proof.
intros B D W I Pair Sep First Second;cbn zeta.
assert(V:eval s(RField 0(Var Local key))=Some(ValWord ptr))by(cbn[eval];rewrite Pair;reflexivity).
destruct(YbQ _ _ _ _ _ _(YdXC s bo arr idx off false B D W I)V First)as(_&Ptr&Kept).
destruct(Ybm _ _ _ _ First)as[L G].
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(now rewrite G).
assert(Du:memaddrs u(bo+n2w off)%w)by(now rewrite(proj1(evaluate_invariants _ _ _ _ First))).
assert(Wu:Yl u bo off=Word arr)by(unfold Yl;rewrite Kept by exact Sep;exact W).
assert(Iu:Ya u(strlit "index")idx)by(unfold Ya;rewrite L;exact I).
assert(Vu:eval u(RField 1(Var Local key))=Some(ValWord len))by(cbn[eval];rewrite L,Pair;reflexivity).
destruct(YbQ _ _ _ _ _ _(YdXC u bo arr idx off true Bu Du Wu Iu)Vu Second)as(_&Len&Kept2).
assert(Ne:forall a:word 64,a<>(a+n2w 8)%w).
{ intros a E;apply(f_equal(fun x=>(x-a)%w))in E;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in E;discriminate. }
split;[rewrite Kept2 by apply Ne;exact Ptr|split;[exact Len|intros a X Y;exact(eq_trans(Kept2 a Y)(Kept a X))]].
Qed.
End QahN.
Module QahO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QahN QUB Qgh Qfm QgX Qx4 QU QZ QaP.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdXE {F}(s u t:state 64 F)bo arr h i off key ptr len frame:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) -> (bo+n2w off)%w<>Ym7 arr(n2w i) ->w2n arr+16*(i+1)<=w2n h ->YmM h ptr len ->len<>n2w 0 ->Yol s arr h i ->holds frame(memory s) ->YiA(cells frame)(fun a=>a=(arr+n2w(16*i))%w \/a=YmO arr i) ->evaluate(YdXB off key false,s)=(None,u) ->evaluate(YdXB off key true,u)=(None,t) ->Yol t arr h(i+1) /\holds frame(memory t).
Proof.
intros Bo D W Ix Value Away Room Range Nonzero Prefix Frame Sep First Second.
destruct(YdXD s u t bo arr(n2w i)off key ptr len Bo D W Ix Value Away First Second)as(Ptr&Len&Other).
destruct(Yzx arr i 8)as[Low High];rewrite N.mul_comm in Low,High.
rewrite Low in Ptr;rewrite High in Len;rewrite High,Low in Other.
split.
- exact(YdRp s t arr h i ptr len Room Prefix Range Nonzero Ptr Len Other).
- eapply(Y5J frame _(memory s)(memory t));[|exact Sep|exact Frame].
intros a Out;apply Other;tauto.
Qed.
End QahO.
Module QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QahN QUB Qgh Qfm QgX Qx4 QU QZ QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QahO Qaa.
Lemma YdXF arr h n a:cells(Y9X arr h n)a ->w2n arr+16*n<=w2n h ->w2n arr<=w2n a/\w2n a+8<=w2n arr+16*n.
Proof.
intros(j&J& [->| ->])Fit.
- rewrite(Yo arr(16*j))by(pose proof(w2n_lt h);lia);lia.
- unfold YmO;rewrite(Yo arr(16*j+8))by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma YdXG src other h i k:w2n src+16*(i+1)<=w2n h ->w2n other+16*k<=w2n h -> (w2n src+16*(i+1)<=w2n other \/w2n other+16*k<=w2n src) ->YiA(cells(Y9X other h k))(fun a=>a=(src+n2w(16*i))%w \/a=YmO src i).
Proof.
intros Fit Other Order a Cell Write;pose proof(YdXF _ _ _ _ Cell Other)as Old.
assert(New:cells(Y9X src h(i+1))a)by(exists i;split;[lia|exact Write]).
pose proof(YdXF _ _ _ _ New Fit);lia.
Qed.
Theorem YdXH {F}(s u t:state 64 F)bo arr other mark i k off key ptr len:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) -> (bo+n2w off)%w<>Ym7 arr(n2w i) ->w2n arr+16*(i+1)<=w2n mark ->w2n other+16*k<=w2n mark -> (w2n arr+16*(i+1)<=w2n other \/w2n other+16*k<=w2n arr) ->YmM mark ptr len ->len<>n2w 0 ->Yol s arr mark i ->Yol s other mark k ->evaluate(YdXB off key false,s)=(None,u) ->evaluate(YdXB off key true,u)=(None,t) ->Yol t arr mark(i+1) /\Yol t other mark k.
Proof.
intros Bo Slot Array Ix Value Away Fit Room Order Range Nz Prefix Other First Second.
exact(YdXE s u t bo arr mark i off key ptr len(Y9X other mark k)Bo Slot Array Ix Value Away Fit Range Nz Prefix Other(YdXG arr other mark i k Fit Room Order)First Second).
Qed.
End QVC.
Module QahP.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QVJ Qsq Qgh QaTb QQ Qae Qan Qcr Qaa Qad Qar QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Lemma YdXI(n:N):1<=n<=heapEnd ->w2n(n2w n:word 64)=n/\(n2w n:word 64)<>n2w 0.
Proof.
intros Range;assert(Hi:heapEnd<dimword 64)by(vm_compute;reflexivity).
assert(E:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;lia).
split;[exact E|intro Z;apply(f_equal w2n)in Z;rewrite E in Z;change(n=0)in Z;lia].
Qed.
Theorem YdXJ {F}(s t:state 64 F)hp fp sp mark ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n YG<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yy ->evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YmM mark ptr len/\len<>n2w 0.
Proof.
intros M A O Low Room Cap Run;destruct(Ychc s t hp fp sp ret M A O Run)as[Result _].
assert(Floor:256<=w2n hp)by(change(w2n YG)with 2701132496 in Low;lia).
destruct(Result Floor)as(ptr&n&Bound&Size& ->);destruct(YdXI n Size)as[E Nz].
exists ptr,(n2w n);split;[reflexivity|split;[apply Ycfp;lia|exact Nz]].
Qed.
Theorem YdXK {F}(s t:state 64 F)hp st pad front mark ret:mapped s ->Yn s hp ->Yb6 s st pad front ->w2n YG<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yy ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YmM mark ptr len/\len<>n2w 0.
Proof.
intros M H S Low Room Cap Run;destruct(YdV0 s t hp st pad front ret M H ltac:(lia)S Run)as[Result _].
assert(Floor:64<=w2n hp)by(change(w2n YG)with 2701132496 in Low;lia).
destruct(Result eq_refl eq_refl Floor)as(ptr&n&Dest&Size& ->);destruct(YdXI n Size)as[E Nz].
assert(P:w2n hp<=w2n ptr<=w2n hp+1).
{ destruct Dest as[->| ->];[lia|rewrite Yo by(pose proof(w2n_lt mark);lia);lia]. }
exists ptr,(n2w n);split;[reflexivity|split;[apply Ycfp;lia|exact Nz]].
Qed.
End QahP.
Module QahQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ.
Import extra.
Import QaM QJ.
Local Opaque evaluate.
Lemma YdXL {F} k sh f args p q tail(s t:state 64 F)ret vs pc ls rt val z mid after:let binding:=DecCall k sh f args(Seq p(Seq q tail))in let bound:=set_var k val(set_locals(locals s)z)in evaluate(binding,s)=(Some(panSem.Return ret),t) ->OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->evaluate(p,bound)=(None,mid) ->evaluate(q,mid)=(None,after) ->reached binding s tail after.
Proof.
intros binding bound Run A L Body First Second.
destruct(Yzj _ _ _ _ _ _ _ _ _ _(reached_root binding s)Run)as(vals&pc' &ls' &rt' &val' &z' &last&A' &L' &_&Body' &At&_).
rewrite A in A';injection A' as<-;rewrite L in L';injection L' as<- <- <-;rewrite Body in Body';injection Body' as<- <-.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
Qed.
End QahQ.
Module QahR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QUB Qfm Qx4 QU QZ QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QVC QahP Qsq Qmt Qsi QJ QQ QN Qak QaD Qax QUM Qaa Qar Qad Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QahQ QaN.
Theorem YdXM {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yl s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->w2n YG<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yy ->YPS s tx rc mark i ->evaluate(YbEM,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached YbEM s Yuf v/\Ya v(strlit "index")(n2w i) /\evaluate(Yuf,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish/\ Yol v tx mark(i+1) /\Yol v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Room Cap[Tx Rc]Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&finish&Args&Look&Wrap&End& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(Yh guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YdXJ en z hp fp sp mark val M A O Front Room Cap Wrap)as(ptr&len& -> &Range&Nz).
set(u:=set_var(strlit "enc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in*.
destruct(proj2(Ychc en z hp fp sp _ M A O Wrap))as(next&P&Ord&Grow&Keep).
assert(Old:forall arr,w2n arr+16*i<=w2n hp ->Yol s arr mark i ->Yol u arr mark i).
{ intros arr Bound H;apply(holds_local(Y9X arr mark i)(memory s)(memory u));[|exact H].
intros a Cell;apply Keep;pose proof(YdXF arr mark i a Cell ltac:(lia));lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(Ychf en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yl u bo 24=Word tx).
{ unfold Yl;change(memory z(bo+n2w 24)%w=Word tx);rewrite Keep;[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Du:memaddrs u(bo+n2w 24)%w)by(change(memaddrs z(bo+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Y1l false)_ u finish ret eq_refl End)as(mid&First&Rest).
destruct(YaE(Y1l true)_ mid finish ret eq_refl Rest)as(v&Second&Tail).
assert(Away:(bo+n2w 24)%w<>Ym7 tx(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(Yzx tx i 8)),!Yo in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply YdXL;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[unfold Ya;rewrite(proj1(Ybm _ _ _ _ Second)),(proj1(Ybm _ _ _ _ First));exact Iu|].
split;[exact Tail|split;[reflexivity|]].
exact(YdXH u mid v bo tx rc mark i i 24(strlit "enc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_introl Order)Range Nz(Old tx ltac:(lia)Tx) (Old rc Fit Rc)First Second).
Qed.
End QahR.
Module QahS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QUB Qfm QU QZ QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QVC Qmt Qsi QJ QQ QN Qak QUM Qaa Qar Qad Qae Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QahR Qac QY.
Theorem YdXN {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yl s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->w2n YG<=w2n hp ->w2n mark<=w2n Yy -> (forall enc next,reached Yaf s YbEM enc ->Yn enc next ->w2n next+17<=w2n mark) ->YPS s tx rc mark i ->evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached Yaf s Yuf v/\Ya v(strlit "index")(n2w i) /\evaluate(Yuf,v)=(Some(panSem.Return ret),finish) /\ memory t=memory finish/\Yol v tx mark(i+1) /\Yol v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Cap Room[T R]Run.
destruct(YbEO s t ret M Run)as(enc&Site&Whole&Loc&Gb&Old).
assert(Cell:w2n(bo+n2w 24)%w+8<=w2n hp)by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
destruct(Old _ hp fp sp A O Cell)as(next&P&Ord&Grow&Same).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(DomE:memaddrs enc(bo+n2w 24)%w)by(rewrite(proj2 Me),<-(proj2 M);exact Dom).
assert(SlotE:Yl enc bo 24=Word tx)by(unfold Yl;rewrite Same;exact Slot).
assert(IndexE:Ya enc(strlit "index")(n2w i))by(unfold Ya;rewrite Loc;exact Index).
assert(Keep:forall arr,w2n arr+16*i<=w2n hp ->Yol s arr mark i ->Yol enc arr mark i).
{ intros arr Span Init;apply(holds_local(Y9X arr mark i)(memory s)(memory enc));[|exact Init].
intros a Owned;pose proof(YdXF arr mark i a Owned ltac:(specialize(Room enc next Site(proj1 P));lia)).
destruct(Old a hp fp sp A O ltac:(lia))as(_&_&_&_&Ecell);exact Ecell. }
destruct(YdXM enc t ret bo tx rc mark next fp sp i Me P Ord(eq_trans Gb Bo)DomE SlotE IndexE BoLow Order ltac:(lia)ltac:(lia) (Room enc next Site(proj1 P))Cap(conj(Keep tx ltac:(lia)T)(Keep rc Fit R))Whole)as(v&finish&At&IndexV&Tail&End&Pair).
exists v,finish;exact(conj(reached_trans _ _ _ _ _ _ Site At)(conj IndexV(conj Tail(conj End Pair)))).
Qed.
End QahS.
Module QxV.
Import Qde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QahN QUB Qfm Qx4 QU QZ QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QVC QahP QJ QQ QN Qak QaD Qax QUM Qaa Qad Qae Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QVJ Qcr ProtectedGlobal Qa2 Qa5 QaM.
Definition YxT:=match find_binding(strlit "rc")Yd4 with Some p=>p|_=>Skip end.
Definition Yum:=match YxT with DecCall _ _ _ _(Seq _(Seq _ tl))=>tl|_=>Skip end.
Local Lemma YdXO {F}:@global_frame(strlit "bo")F(Yh guestFn_encode_receipt).
Proof. apply(YbN _ _(YbK _ 16));vm_compute;reflexivity. Qed.
Import QahQ.
Theorem YdXP {F}(s t:state 64 F)ret bo tx rc mark hp st pad front i:mapped s ->Yn s hp ->Yb6 s st pad front ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 32)%w ->Yl s bo 32=Word rc ->Ya s(strlit "index")(n2w i) ->w2n front<=w2n bo ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*(i+1)<=w2n hp ->w2n YG<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yy ->Yol s tx mark(i+1) ->Yol s rc mark i ->evaluate(YxT,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached YxT s Yum v/\evaluate(Yum,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish/\ YPS v tx rc mark(i+1).
Proof.
intros M A O Bo Dom Slot Index Floor BoLow Order Fit Front Room Cap Tx Rc Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&finish&Args&Look&Wrap&End& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YdXK en z hp st pad front mark val M A O Front Room Cap Wrap)as(ptr&len& -> &Range&Nz).
set(u:=set_var(strlit "rc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in*.
pose proof(YdV1 en z hp st pad front _ M A ltac:(lia)O Wrap)as Keep.
assert(Old:forall arr k,w2n front<=w2n arr ->w2n arr+16*k<=w2n hp ->Yol s arr mark k ->Yol u arr mark k).
{ intros arr k Low Bound H;apply(holds_local(Y9X arr mark k)(memory s)(memory u));[|exact H].
intros a Cell;pose proof(YdXF arr mark k a Cell ltac:(lia));apply Keep;lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(YdXO en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yl u bo 32=Word rc).
{ unfold Yl;change(memory z(bo+n2w 32)%w=Word rc);rewrite Keep;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Du:memaddrs u(bo+n2w 32)%w)by(change(memaddrs z(bo+n2w 32)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "rc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(YdXB 32(strlit "rc")false)_ u finish ret eq_refl End)as(mid&First&Rest).
destruct(YaE(YdXB 32(strlit "rc")true)_ mid finish ret eq_refl Rest)as(v&Second&Tail).
assert(Away:(bo+n2w 32)%w<>Ym7 rc(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(Yzx rc i 8)),!Yo in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply YdXL;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[exact Tail|split;[reflexivity|]].
destruct(YdXH u mid v bo rc tx mark i(i+1)32(strlit "rc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_intror Order)Range Nz(Old rc i ltac:(lia)ltac:(lia)Rc) (Old tx(i+1)ltac:(lia)ltac:(lia)Tx)First Second)as(R&T);exact(conj T R).
Qed.
End QxV.
Module QVR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import Qsi QJ QT.
Import panLang.
Import panProps.
Import Ast.
Import QxV QaM QnM QfB.
Example receipt_after_transaction_stores:prefix_target(Yvu(strlit "rc"))[strlit "index"]Yuf=Some YxT.
Proof. vm_compute;reflexivity. Qed.
Theorem YdXQ {F}(s t:state 64 F)ret:evaluate(Yuf,s)=(Some(panSem.Return ret),t) ->exists u last,caller_path(Yvu(strlit "rc"))YxT u Yuf s/\ FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index") /\ evaluate(YxT,u)=(Some(panSem.Return ret),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros Run;destruct(Yhd _ _ _ _ receipt_after_transaction_stores Yuf s s t ret(reached_root _ _)Run)as(u&last&Cut&At&Slots&End).
destruct(Ysl _ _ _ _ _ Cut _ _ End)as(finish&Body&Mg);rewrite Run in Body;injection Body as<-.
exists u,last;split;[exact Cut|split;[apply Slots;auto with datatypes|split;[exact End|]]].
split;[exact(eq_sym(f_equal fst Mg))|exact(eq_sym(f_equal snd Mg))].
Qed.
End QVR.
Module QVK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qfm QU QZ QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import Qmt Qsi QJ QQ QN Qak QUM Qar Qad Qae Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import Qac QY.
Import QahS QVR QxV QaM QnM Qsw SiteTracker Qcr.
Definition YdXR {F}(s:state 64 F)tx rc(mark:word 64)i:=exists bo hp fp sp,YaI s hp fp sp/\YbA hp fp sp/\FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\ memaddrs s(bo+n2w 24)%w/\Yl s bo 24=Word tx/\w2n bo+88<=w2n tx/\ w2n tx+16*(i+1)<=w2n rc/\w2n rc+16*i<=w2n hp/\w2n YG<=w2n hp/\w2n mark<=w2n Yy/\ (forall enc next,reached Yaf s YbEM enc ->Yn enc next ->w2n next+17<=w2n mark) /\ (forall u,reached Yaf s YxT u ->exists heap st pad front,Yn u heap/\Yb6 u st pad front/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ memaddrs u(bo+n2w 32)%w/\Yl u bo 32=Word rc/\w2n front<=w2n bo/\w2n rc+16*(i+1)<=w2n heap/\ w2n YG<=w2n heap/\w2n heap+9<=w2n mark).
Definition YdXS {F}(s:state 64 F)tx rc mark i:= (forall v u,reached Yaf s Yuf v ->caller_path(Yvu(strlit "rc"))YxT u Yuf v ->Yol v tx mark(i+1) ->Yol v rc mark i ->Yol u tx mark(i+1) /\Yol u rc mark i) /\ (forall v finish ret,reached Yaf s Yum v ->evaluate(Yum,v)=(Some(panSem.Return ret),finish) ->YPS v tx rc mark(i+1) ->YPS finish tx rc mark(i+1)).
Theorem YdXT {F}(s t:state 64 F)ret tx rc mark i:mapped s ->Ya s(strlit "index")(n2w i) ->YdXR s tx rc mark i ->YdXS s tx rc mark i ->YPS s tx rc mark i ->evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->YPS t tx rc mark(i+1).
Proof.
intros M Index(bo&hp&fp&sp&A&O&Bo&Dom&Slot&BL&Order&Fit&Front&Cap&Room&Layout) [Middle Suffix]Initial Run.
destruct(YdXN s t ret bo tx rc mark hp fp sp i M A O Bo Dom Slot Index BL Order Fit Front Cap Room Initial Run)as(v&end1&At&Iv&Tail&Mt&Tx&Rc).
destruct(YdXQ v end1 ret Tail)as(u&last&Cut&Lu&Receipt&Ml&_).
assert(AtU:reached Yaf s YxT u)by(eapply reached_trans;[exact At|apply Yaa;exact(YAH _ _ _ _ _ Cut)]).
destruct(Layout u AtU)as(heap&st&pad&front&H&Scr&Bu&Du&SlotU&Floor&FitU&FrontU&RoomU).
destruct(Middle v u At Cut Tx Rc)as(Tu&Ru).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold Ya;rewrite Lu;exact Iv).
destruct(YdXP u last ret bo tx rc mark heap st pad front i(path_mapped _ _ _ _ M AtU)H Scr Bu Du SlotU Iu Floor BL Order FitU FrontU RoomU Cap Tu Ru Receipt)as(w&finish&Step&End&Mw&Pair).
pose proof(Suffix w finish ret(reached_trans _ _ _ _ _ _ AtU Step)End Pair)as Kept.
unfold YPS,Yol in*;rewrite Mt,<-Ml,Mw;exact Kept.
Qed.
End QVK.
Module QahT.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qbp Qan QlY Qcr QlJ QG QkC Qbv.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QY.
Import alignment.
Import Qan QlY Qcr Qcb Qc7 QQ Qbp.
Local Opaque guestAst Yi Ybe.
  Import Qvj Qan QlY Qcr QY.
Theorem YdXU {F}(s u v:state 64 F)p q:mapped s ->base_addr s=n2w sourceBase ->Yim p=true ->reached QG.entry_call s p u ->reached p u q v ->Yb6 v Yc1 Yc0 YG.
Proof.
intros M Base Mark Path Child;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(first&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdIs YgB _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdIs Ynl _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdIs YnR _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
exact(Y97 entry a b c M Base Mem Sha Sponge q v(QY.reached_trans _ _ _ _ _ _ T3 Child)).
Qed.
End QahT.
Module QVD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah QeL QnM QJ SiteTracker QG QQ QN QT QY Qaw Qb7 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB Qav Qcb Qan QgF QaP QbY Qak QUQ Qar QaXI QxV Qc7 QahT Qdo QaS Qbg Qcr.
Local Definition YdXV(p:prog 64):=Ywh p||match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rc" /\f=strlit "encode_receipt")|_=>false end.
Local Example outside_heap_writers:forallb(YaF YdXV Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_after_output:forallb(cut_entry Yim Ywh Yv3)(functions guestAst)=true/\ Yfu Yim Ywh Yv3 QG.entry_call=true/\ Yfu Yim Ywh Yv3 Yaf=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdXW input ctxt s0 k rows en top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YjN rows ->reached YjN rows Yaf en ->Yn rows top ->w2n top<=w2n Yy -> (exists hp fp sp,YaI en hp fp sp/\YbA hp fp sp/\w2n top<=w2n hp) /\ forall u,reached Yaf en YxT u ->exists hp,Yn u hp/\w2n top<=w2n hp<=w2n Yy/\ Yb6 u Yc1 Yc0 YG.
Proof.
intros D start Sites Rows Within Top Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Rows Within)as At.
assert(Floor:YaK(w2n top)(globals rows))by(exists top;split;[exact Top|lia]).
assert(Heap:forall p u,reached YjN rows p u ->YdXV p=true ->exists hp,Yn u hp/\w2n top<=w2n hp<=w2n Yy).
{ intros p u Site Mark;exact(YpQ YdXV YjN rows u p(w2n top)outside_heap_writers(YJ _ _(proj1 M)_ _ Rows)ltac:(pose proof receipt_array_cuts;tauto)Floor Site Mark). }
split.
- destruct(Ycp3 start en M Base Sites At)as(hp&fp&sp&Ptr&Ord).
destruct(Heap _ _ Within eq_refl)as(h&H&Low&_).
pose proof(proj1 Ptr)as P;change(Yn en hp)in P;unfold Yn in H,P;rewrite P in H;injection H as<-.
exists hp,fp,sp;auto.
- intros u Visit;destruct(Heap _ _(reached_trans _ _ _ _ _ _ Within Visit)eq_refl)as(hp&H&B).
exists hp;split;[exact H|split;[exact B|]].
destruct body_after_output as(Closed&Root&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&s&Mark&Seen&Path).
exact(YdXU start s u p YxT M Base Mark Seen(reached_trans _ _ _ _ _ _ Path Visit)).
Qed.
End QVD.
Module QWa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QnM QJ SiteTracker QU QG QN QT Qb7 Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB QaN QaI Qam QZ Qan QbF Qbp Qaa QaP QUv QbY Qak.
Theorem YdXX input ctxt s0 k rows en tx rc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YjN rows ->Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->reached YjN rows Yaf en ->exists bo published,reached YjN rows Y5a published/\reached Y5a published Yaf en/\ FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) /\memaddrs published(bo+n2w 24)%w/\ memaddrs published(bo+n2w 32)%w/\Yl published bo 24=Word tx/\Yl published bo 32=Word rc/\ w2n YG<=w2n bo/\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc To.
destruct(YdX9 input ctxt s0 k rows tx rc D Sites At Tx Rc)as(bo&Bo&Dom&Slot&Front&Gap).
pose proof receipt_array_cuts as(_&_&_&_&_&_&_&Shape).
rewrite Shape in To.
destruct(Ya5 _ _ _ _ To)as[(Bad&_)|(q&t&Edge&Way)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Put)].
{ destruct(Ya5 _ _ _ _ Way)as[(Bad&_)|(p&u&E&_)];[discriminate Bad|inversion E]. }
destruct(YbQ rows t _(Var Local(strlit "rcs"))_ rc(YdJ rows _ _ 32 Bo)Rc Put)as(Address&Written&Other).
assert(Diff:(bo+n2w 24)%w<>(bo+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt tx);lia);lia).
destruct(Ybm _ _ _ _ Put)as(_&G).
exists bo,t;split;[rewrite Shape;eapply reached_child;[apply reached_root|exact Edge]|].
split;[exact Way|rewrite G;split;[exact Bo|]].
rewrite(proj1(evaluate_invariants _ _ _ _ Put));split;[exact Dom|split;[exact Address|]].
unfold Yl in*;rewrite Other by exact Diff;auto.
Qed.
End QWa.
Module QVF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah Qey QeL QnM QJ SiteTracker QU QG QQ QN QT QY Qb7 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB QZ Qan QgF Qag QaP QbY Qak QVD QWa QVK QxV Qac QVB Qmt.
Definition YdXY {F}(rows en:state 64 F)tx rc:=forall bo published,reached YjN rows Y5a published ->reached Y5a published Yaf en ->FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) ->Yl published bo 24=Word tx ->Yl published bo 32=Word rc ->Yl en bo 24=Word tx/\forall u,reached Yaf en YxT u ->Yl u bo 32=Word rc.
Definition YdXZ {F}(en:state 64 F)(mark:word 64):= (forall u hp,reached Yaf en YbEM u ->Yn u hp ->w2n hp+17<=w2n mark) /\ (forall u hp,reached Yaf en YxT u ->Yn u hp ->w2n hp+9<=w2n mark).
Theorem YdXa input ctxt s0 k rows en caller site tx rc mark top n i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YjN rows ->reached YjN rows Yaf en ->lreach YjN rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->i<n ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yn rows top ->w2n top<=w2n mark<=w2n Yy ->YdXY rows en tx rc ->YdXZ en mark ->YdXR en tx rc mark i.
Proof.
intros D start Sites Rows Within Path Tx Rc I Gap End Top Cap Survive[TxRoom RcRoom].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loc:forall k,In k[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)k=FLOOKUP(locals rows)k).
{ intros k0 A;apply(Yjq k0 YjN rows site caller);[|exact Path].
exact(proj1(forallb_forall _ _)QVB.receipt_tail_slots k0 A). }
unfold Ya in Tx,Rc;rewrite Loc in Tx,Rc by(cbn;auto).
destruct(YdXX input ctxt s0 k rows en tx rc D Sites Rows Tx Rc Within)as(bo&pub&Edge&To&Bo&D24&D32&T24&T32&Front&Left).
destruct(YdXW input ctxt s0 k rows en top D Sites Rows Within Top ltac:(lia))as((hp&fp&sp&P&O&High) &Geom).
specialize(Survive bo pub Edge To Bo T24 T32)as(T&R).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rows Edge))as C.
assert(Globals:forall p z,reached Y5a pub p z ->FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo)).
{ intros p z At;rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yn6 Y5a=true)At));exact Bo. }
assert(Domain:forall p z,reached Y5a pub p z ->memaddrs z=memaddrs pub).
{ intros p z At;pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rows Edge))as Mp.
rewrite(proj2(path_mapped _ _ _ _ Mp At));exact(eq_sym(proj2 Mp)). }
exists bo,hp,fp,sp;split;[exact P|split;[exact O|split;[exact(Globals _ _ To)|]]].
rewrite(Domain _ _ To);split;[exact D24|split;[exact T|split;[exact Left|]]].
split;[lia|split;[lia|split;[lia|split;[lia|split;[exact TxRoom|]]]]].
intros u Visit;destruct(Geom u Visit)as(h&H&B&Layout).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as A.
exists h,Yc1,Yc0,YG.
rewrite(Domain _ _ A);split;[exact H|split;[exact Layout|split;[exact(Globals _ _ A)|split;[exact D32|]]]].
split;[exact(R _ Visit)|split;[exact Front|split;[lia|split;[lia|exact(RcRoom _ _ Visit H)]]]].
Qed.
End QVF.
Module QahU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qas Qa8 QaY3 QbL QaP QaS QaM QaX Qae.
Import QxV Qmt Qcv.
Definition YdXb(p:prog 64):=p=YbEM \/p=YxT.
Theorem YdXc {F}(s t:state 64 F)p hp ret:YdXb p ->code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaK(w2n hp)(globals t).
Proof.
intros[->| ->]C H Cap Run;lazymatch type of Run with evaluate(?q,_)=_=>refine(Yh2 q s t(w2n hp)ret C eq_refl eq_refl eq_refl _ Run)end.
all:exists hp;split;[exact H|lia].
Qed.
End QahU.
Module Q1f.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbH Qav QN QT QWD Qbp.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_binding_spine b|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f&&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem YdXd {F} p(s u v:state 64 F)goal:checked_binding_spine p=true ->code s=Yi ->mark goal=true ->reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAt;[exact(binding_spine_path p Q s u goal C A Mark)|exact(binding_spine_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Q1f.
Module QahV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QcC QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QhS QaW QbL QaM QaX QY.
Fixpoint route_root_checks(ds:list lexical_edge)(mark:prog 64->bool)(root:prog 64):bool:=match ds with|[]=>true|_::rest=>let tag:=YJ9 rest mark in negb(tag root) &&excludes_site(Yip tag(Yjw tag))(fun _=>true)root&&route_root_checks rest mark root end.
Theorem YdXe {F} ds mark body goal root(start entry last:state 64 F):unique_route ds mark body goal ->route_root_checks ds mark root=true ->code start=Yi ->reached QG.entry_call start root entry ->reached root entry goal last ->exists s,reached root entry body s/\follows_route ds body s goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p U Checks C Base Reach.
- destruct U as[->_];exists last;split;[exact Reach|split;reflexivity].
- cbn[unique_route]in U;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct U as[((Decl&Parents) &Only&_&_)Tail].
cbn[route_root_checks]in Checks;apply andb_true_iff in Checks as[Q More];apply andb_true_iff in Q as[Off OK];apply Bool.negb_true_iff in Off.
destruct(IH b Tail More C Base Reach)as(u&At&Steps).
destruct(Ygi _ _ _ Decl Parents root entry u b(YJ _ _ C _ _ Base)OK Off At(YbRB _ _ _ _ Tail))as(a&s&V&Step& [Marked|(f&args&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(Yc3(Yjw(YJ9 rest mark))_ _ _ _ C(reached_trans _ _ _ _ _ _ Base V)Marked)as In;rewrite Only in In;destruct In as[<-|[]].
exists s;split;[exact V|exists b,u;auto].
Qed.
End QahV.
Module QahW.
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
Import QT QN QJ QbY Qc7.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YdXf(p:prog 64):=match p with DecCall k _ f _(Seq(Store _(RField 0(Var Local n)))_)=>bool_decide(k=strlit "enc") &&bool_decide(f=strlit "encode_transaction") &&bool_decide(n=strlit "enc")|_=>false end.
End QahW.
Module Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac Qhf QbY Qab Qau Qfw.
Import Qas Qb7 Qa8 QaY3 QbL QnM QaP Qak Qaf QaM QaX Qae.
Import QVF QxV Qmt.
Import QahU Q1f QA4 QahW QfB.
Definition YdXg(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rc") &&bool_decide(f=strlit "encode_receipt") |_=>false end.
Definition encoder_mark(tx:bool):prog 64->bool:=if tx then YdXf else YdXg.
Definition YdXh(tx:bool):=if tx then YbEM else YxT.
Example encoder_spines:forall tx,let mark:=encoder_mark tx in let site:=YdXh tx in forallb(YaF mark YyP)(functions guestAst)=true/\ checked_binding_spine mark YyP Yaf=true/\mark site=true/\ prefix_target mark[]Yaf=Some site.
Proof. intros[];vm_compute;repeat split;reflexivity. Qed.
Theorem YdXi {F}tx(s t u:state 64 F)ret:code s=Yi ->reached Yaf s(YdXh tx)u ->evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->exists last,evaluate(YdXh tx,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
intros C At Run;destruct(encoder_spines tx)as(Closed&Scan&Name&Route).
destruct(Yhd _ _ _ _ Route Yaf s s t ret(reached_root _ _)Run)as(enc&last&Way&Visit&Slots&Eval).
destruct(Ysl _ _ _ _ _ Way _ _ Eval)as(finish&Body&Mg);rewrite Run in Body;injection Body as<-.
pose proof(YdXd(encoder_mark tx)YyP Closed Yaf s u enc(YdXh tx)Scan C Name At Visit)as ->.
exists last;exact(conj Eval(f_equal snd Mg)).
Qed.
Import QVD.
Definition YdXj {F}(last:state 64 F)(mark:word 64):=forall endp,Yn last endp ->w2n endp<=w2n Yy ->w2n endp+17<=w2n mark.
Theorem YdXk input ctxt s0 k rows en last top mark ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YjN rows ->reached YjN rows Yaf en ->Yn rows top ->w2n top<=w2n Yy ->evaluate(Yaf,en)=(Some(panSem.Return ret),last) ->YdXj last mark ->YdXZ en mark.
Proof.
intros D start Sites Rows En H Cap Run Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rows En))as Me.
destruct(YdXW input ctxt s0 k rows en top D Sites Rows En H Cap)as((hp&fp&sp&P&O&_) &Receipt).
assert(Bound:forall tx u next,reached Yaf en(YdXh tx)u ->Yn u next ->w2n next<=w2n Yy ->w2n next+17<=w2n mark).
{ intros tx u next Visit Heap Limit;destruct(YdXi tx en last u ret(proj1 Me)Visit Run)as(z&Tail&Frame).
destruct(YdXc u z(YdXh tx)next ret ltac:(destruct tx;[left|right];reflexivity) (YJ _ _(proj1 Me)_ _ Visit)Heap Limit Tail)as(endp&Ptr&Grow&LimitEnd);rewrite<-Frame in Ptr;specialize(Room endp Ptr LimitEnd);lia. }
split;intros u next Visit Heap.
- destruct(YbEO en last ret Me Run)as(enc&Site&_&_&_&Old).
destruct(encoder_spines true)as(Closed&Scan&Name&_).
pose proof(YdXd(encoder_mark true)YyP Closed Yaf en u enc YbEM Scan(proj1 Me)Name Visit Site)as<-.
destruct(Old(n2w 0)hp fp sp P O ltac:(change(0+8<=w2n hp);destruct O as(Low&_);unfold sourceBase in Low;lia))as(h&Q&Ord&_).
pose proof(proj1 Q)as Same;rewrite Heap in Same;injection Same as<-.
exact(Bound true u next Visit Heap(proj1(proj2 Ord))).
- destruct(Receipt u Visit)as(h&P0& (_&Hi) &_);unfold Yn in P0;rewrite Heap in P0;injection P0 as<-.
pose proof(Bound false u next Visit Heap Hi);lia.
Qed.
End Q1b.
Module QahX.
Import QbB Qaf Qdc.
Import extra.
Import Qdm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QG QJ Qak QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaR Qmz.
Open Scope N_scope.
Import QaP QaX.
Import QtJ ProtectedGlobal.
Import QaB QbY QagC QgB.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Theorem YdXl {F}(s t:state 64 F)i:code s=Yi ->Ya s(strlit "i")(n2w i) ->evaluate(YdI,s)=(None,t) ->exists d z en last val ret,reached YdI s Ym9 d/\ evaluate(Ym9,d)=(Some(panSem.Return val),z) /\memory d=memory s/\ reached YdI s Yaf en/\Ya en(strlit "index")(n2w i) /\memory en=memory z/\ evaluate(Yaf,en)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals t=globals last/\globals d=globals s.
Proof.
intros C Ix Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&D&Cont& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym9,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in*;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in*.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter&Sh&Rt).
assert(Rd:reached YdI s Ym9 d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached YdI s YaiA c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(Yqr _ _ _ _ Cont)as(c0&Sk&Tail);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(Yqr _ _ _ _ Tail)as(mid&RunCall&End).
assert(Site:reached YdI s YLs c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(YbM _ _ _ _ _ RunCall Logic.I)as(vals&p&binds&sh&ret&last&A&L&Body&_& ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold Ya in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yaf,One)))by(vm_compute;reflexivity).
destruct(YdSH c _ _ _ _ _ _ _ _(YJ _ _ C _ _ Rc)Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tick:clock c<>0)by(exact(YkA _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:QJ.entry_call c(strlit "process_transaction")[loc "tx";loc "i"]Yaf ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick)))end.
assert(At:reached YdI s Yaf en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:Ya en(strlit "index")(n2w i))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yqr _ _ _ _ End)as(tmp&Sk&Inc);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YcZ _ _ _ _ Inc)as(advance&_& ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.
Theorem YdXm {F}(s t:state 64 F)i:code s=Yi ->Ya s(strlit "i")(n2w i) ->evaluate(YdI,s)=(None,t) ->exists d z en last val ret,reached YdI s Ym9 d/\ evaluate(Ym9,d)=(Some(panSem.Return val),z) /\memory d=memory s/\ reached YdI s Yaf en/\Ya en(strlit "index")(n2w i) /\memory en=memory z/\ evaluate(Yaf,en)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals t=globals last.
Proof.
intros C Index Run.
destruct(YdXl s t i C Index Run)as(d&z&en&last&val&ret&Fields).
exists d,z,en,last,val,ret;tauto.
Qed.
End QahX.
Module QahY.
Import Qae Qaz Qap.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY Qdx QcW QU QaR QN QT.
Open Scope N_scope.
Import QTF QGu QJ Qfm QUM QahI Q1b QaS Qaf QahX Qmz Qak.
Theorem YdXn {F} root(start s t:state 64 F)ds js tx rc mark limit:block_transactions s t ds js ->code start=Yi ->(forall low,YaK low(globals t) ->low+32<=w2n mark) -> (forall head next i,reached root start Yet head ->Yan tx_guard head=true ->evaluate(YdI,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->i<limit ->YdXj next mark ->YPS head tx rc mark i ->YPS next tx rc mark(i+1)) ->forall i,i+N.of_nat(List.length ds)<=limit ->reached root start Yet s ->Ya s(strlit "i")(n2w i) ->YPS s tx rc mark i ->YPS t tx rc mark(i+N.of_nat(List.length ds)).
Proof.
intros Trace C End Step;revert End;induction Trace;intros End i Cap At Ix P.
- now rewrite N.add_0_r.
- pose proof(proj2(Ybqz root start s u At H H0))as Next.
pose proof(Yhx(strlit "i")YdI 1 eq_refl(dec_clock s)(n2w i)Ix)as Stride.
rewrite H0 in Stride;rewrite word_add_n2w in Stride.
cbn[List.length]in Cap;rewrite Nat2N.inj_succ in Cap.
assert(Room:YdXj u mark).
{ intros hp P0 Cap0.
assert(Floor:YaK(w2n hp)(globals u))by(exists hp;repeat split;auto;lia).
pose proof(End _(YdWU _ _ _ _ _ Trace(YJ _ _ C _ _ Next)Floor));lia. }
specialize(IHTrace End(i+1)ltac:(lia)Next Stride(Step _ _ _ At H H0 Ix ltac:(lia)Room P)).
cbn[List.length];rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat(List.length decoded)))with(i+1+N.of_nat(List.length decoded))by lia;exact IHTrace.
Qed.
Theorem YdXo {F} root(start s t:state 64 F)tx rc mark n:code start=Yi ->reached root start Yet s ->evaluate(Yet,s)=(None,t) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaK low(globals t) ->low+32<=w2n mark) -> (forall head next i,reached root start Yet head ->Yan tx_guard head=true ->evaluate(YdI,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->i<n ->YdXj next mark ->YPS head tx rc mark i ->YPS next tx rc mark(i+1)) ->YPS t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Step.
destruct(YaB YE Yet s)as(k&Work).
destruct(YaiH s t _ k(YJ _ _ C _ _ At)Run Work)as(_&Full);destruct(Full eq_refl)as(ds&js&Trace&_).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(Ycp9 _ _ _ _ _ _ Trace Ix Num)as H.
change(YeQ(n2w 0))with 9223372036854775808 in H.
unfold YeQ in H;rewrite w2n_n2w in H.
change(dimword 64)with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite(N.mod_small n)in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(YdXn root start s t ds js tx rc mark n Trace C End Step 0 ltac:(lia)At Ix)as FullPrefix.
rewrite<-Count;apply FullPrefix;split;intros j J;lia.
Qed.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:memory t=memory s ->YPS s tx rc h i ->YPS t tx rc h i.
Proof. unfold YPS,Yol;intros E;rewrite E;trivial. Qed.
Theorem YdXp {F} root(start s t:state 64 F)tx rc mark n:code start=Yi ->reached root start Yet s ->evaluate(Yet,s)=(None,t) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaK low(globals t) ->low+32<=w2n mark) -> (forall head d z v i,reached root start Yet head ->Yan tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdI(dec_clock head)Ym9 d ->evaluate(Ym9,d)=(Some(panSem.Return v),z) ->YPS d tx rc mark i ->YPS z tx rc mark i) -> (forall head en last ret i,reached root start Yet head ->Yan tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdI(dec_clock head)Yaf en ->Ya en(strlit "index")(n2w i) ->evaluate(Yaf,en)=(Some(panSem.Return ret),last) ->YdXj last mark ->YPS en tx rc mark i ->YPS last tx rc mark(i+1)) ->YPS t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Decode Process.
apply(YdXo root start s t tx rc mark n C At Run Ix Num Bound End).
intros head next i Site Active Iter Index Small Room P.
destruct(YdXm(dec_clock head)next i(YJ _ _ C _ _ Site)Index Iter)as(d&z&en&last&val&ret&Rd&D&Md&Rp&Id&Me&Body&Mt&G).
assert(R:YdXj last mark)by(unfold YdXj,Yn in*;rewrite<-G;exact Room).
pose proof(Decode head d z val i Site Active Index Small Rd D(descriptor_memory_equal head d _ _ _ _ Md P))as After.
exact(descriptor_memory_equal last next _ _ _ _ Mt(Process head en last ret i Site Active Index Small Rp Id Body R(descriptor_memory_equal z en _ _ _ _ Me After))).
Qed.
End QahY.
Module QahZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qag3 QnM Qdo Qc7 Qav QJ Qae Qad QN QaS.
Open Scope N_scope.
Import Qsw QaM QbY SiteTracker Qaq Qagz.
Import Qaf.
Local Definition YdXq(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaF YdXq writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example root_writers:forallb(YaF(Yvu(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdXr {F}(last caller:state 64 F)site args mark low:code last=Yi ->YaK low(globals last) ->lreach YfC last site caller ->YN site(strlit "build_mpt_indexed")args ->Yn caller mark ->low+32<=w2n mark.
Proof.
intros C Floor P Here Mark.
destruct(YtP(Yvu(strlit "txroot"))(strlit "build_mpt_indexed")YfC Qag3.tx_root_allocation last caller site args eq_refl P Here)as(mid&Pre&Path).
pose proof(Yaa _ _ _ _(YAH _ _ _ _ _ Pre))as Visit.
destruct(YpQ(Yvu(strlit "txroot"))YfC last mid Qag3.tx_root_allocation low root_writers C eq_refl Floor Visit eq_refl)as(hp&H&Bound&Cap).
pose proof(YJ _ _ C _ _ Visit)as Cm;rewrite(proj1 final_execution_builder_shapes)in Path.
destruct(YdRz mid caller "txroot" 32 _ site args hp Cm H Cap Path Here)as(u&Enter&Rest&_&_&Heap&Grow&Hi).
pose proof(Ydb _ _ _ _ Cm Enter)as Cu.
assert(Seen:YdXq site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
lazymatch type of Rest with lreach ?q _ _ _=>destruct(YpQ YdXq q u caller site(w2n(Yab hp(n2w 32)))outside_writers Cu eq_refl ltac:(exists(Yab hp(n2w 32));split;[exact Heap|lia]) (Yaa _ _ _ _ Rest)Seen)as(actual&A&Fit&_)end.
unfold Yn in A;rewrite Mark in A;injection A as<-;change(w2n(n2w 32:word 64))with 32 in Grow;lia.
Qed.
End QahZ.
Module Qaha.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY QaR QT.
Open Scope N_scope.
Import QJ Qfm QUM.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:memory t=memory s ->YPS s tx rc h i ->YPS t tx rc h i.
Proof. unfold YPS,Yol;intros E;rewrite E;trivial. Qed.
End Qaha.
Module Qahb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QUB QaP Qae Qaa QgX Qfm QJ SiteTracker QbY Qb7 QG QaS Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 QeL QT QaP QaM QnM QahF QMB QUM Qmz QaR.
Lemma active_transaction_iteration {F}(s:state 64 F):Yan tx_guard s=true ->reached Yet s YdI(dec_clock s).
Proof.
intros Active;unfold Yan in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Lemma YdXs arr mark(top:word 64)i:w2n arr+16*i<=w2n top ->owned_below(Y9X arr mark i)top.
Proof.
intros Fit a(j&J& [->| ->]).
- rewrite(Yo arr(16*j))by(pose proof(w2n_lt top);lia);lia.
- unfold YmO;rewrite(Yo arr(16*j+8))by(pose proof(w2n_lt top);lia);lia.
Qed.
Theorem YdXt input ctxt s0 k rows d z tx rc mark top i val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YjN rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Ym9 d ->w2n tx+16*i<=w2n top ->w2n rc+16*i<=w2n top ->evaluate(Ym9,d)=(Some(panSem.Return val),z) ->YPS d tx rc mark i ->YPS z tx rc mark i.
Proof.
intros D start Sites At Hp Cap Site Tx Rc Run[A B].
assert(Floor:YaK(w2n top)(globals rows))by(exists top;split;[exact Hp|lia]).
assert(Keep:forall arr,w2n arr+16*i<=w2n top ->Yol d arr mark i ->Yol z arr mark i).
{ intros arr Room Before;apply(YdWQ input ctxt s0 k YjN rows d z(w2n top)(Y9X arr mark i)val D ltac:(pose proof receipt_array_cuts;tauto)Sites At Floor Site(YdXs arr mark top i Room)Before Run). }
split;[exact(Keep tx Tx A)|exact(Keep rc Rc B)].
Qed.
End Qahb.
Module Qahc.
Import QahY QahZ Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaP Qae Qfm QY QJ Qaq SiteTracker QbY Qb7 QQ QG Qah Qak QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 QSc Qaf QY QeL QT Qak QaP Qsw QaM QnM Qag3 Qah0 QUM QaR Qahb Qagy Qagz Qey QoW.
Definition YdXu {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start YjN rows ->lreach YjN rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yn rows top ->Yn caller mark ->w2n top<=w2n mark<=w2n Yy -> (forall head en last ret i,reached YjN rows Yet head ->Yan tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdI(dec_clock head)Yaf en ->Ya en(strlit "index")(n2w i) ->evaluate(Yaf,en)=(Some(panSem.Return ret),last) ->YdXj last mark ->YPS en tx rc mark i ->YPS last tx rc mark(i+1)) /\ (forall head last,reached YjN rows Yet head ->Ya head(strlit "i")(n2w 0) ->evaluate(Yet,head)=(None,last) ->reached YjN rows YfC last ->lreach YfC last site caller ->YPS last tx rc mark n ->YPS caller tx rc mark n).
Definition YdXv(args:list(exp 64)):=Some args=List.nth_error Y3A 0 \/Some args=List.nth_error Y3A 1.
Definition YdXw {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall en site caller key root arr n mark,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller -> ((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->select_args[Var Local key;Var Local(strlit "ntx");Var Local root] ->YN site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->Yn caller mark ->w2n arr+16*n<=w2n mark ->Yol caller arr mark n.
Theorem YdXx select_args input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->YdXu select_args start ->YdXw select_args start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices Selected Here Arr Count Small Hp Fit.
set(args:=[Var Local key;Var Local(strlit "ntx");Var Local root])in*.
destruct(YdVX input ctxt s0 k block site caller args D Sites At Path Here)as(source&rows&tx&rc&n&top&Pub&Rows&Trail&Tx&Rc&N&_&_&Size&Left&Right&Cap&Heap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ Rows)as C.
assert(C0:code caller=Yi)by exact(Ydb _ _ _ _ C Trail).
destruct(YdVl rows caller site args top C0 Trail Here Heap Cap)as(mark' &H&Bounds).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Same:n=count).
{ unfold Ya in N,Count;rewrite Count in N;injection N as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
subst count.
destruct(Updates block rows site caller args tx rc mark top n At Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bounds)as(Process&Post).
destruct(YtP YaiB(strlit "build_mpt_indexed")YjN(Seq Yet YfC)rows caller site args eq_refl Trail Here)as(head&Prefix&Rest).
pose proof(Yaa _ _ _ _(YAH _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial(seq_left_run Yet YfC head))as Loop.
destruct(YdS0 head caller Yet YfC site args ltac:(change(~In args[]);auto)Rest Here)as(last&Run&_&Tail).
pose proof(YcpD start head M(reached_trans _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:Ya head(strlit "ntx")(n2w n)).
{ unfold Ya in*;rewrite<-(Yjq(strlit "ntx") (Seq Yet YfC)head site caller eq_refl Rest);exact N. }
assert(Final:YPS last tx rc mark n).
{ apply(YdXp YjN rows head last tx rc mark n C Loop Run Ix Num Size);[| |exact Process].
{ intros low Floor;apply(YdXr last caller site args mark low);try assumption.
rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YJ _ _ C _ _ Loop). }
intros u d z val i Site Active Index Bound Body Eval Pair.
pose proof(reached_trans _ _ _ _ _ _ Site(active_transaction_iteration u Active))as R.
apply(YdXt input ctxt s0 k rows d z tx rc mark top i val D Sites Rows Heap Cap(reached_trans _ _ _ _ _ _ R Body));try assumption;lia. }
pose proof(reached_child _ _ _ _ _ _ Initial(seq_right_run _ _ _ _ Run))as After.
destruct(Post head last Loop Ix Run After Tail Final)as(A&B).
destruct Choices as[(-> &_)|(-> &_)];unfold Ya in*;[rewrite Tx in Arr|rewrite Rc in Arr];injection Arr as<-;assumption.
Qed.
Theorem YdXy input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->YdXu YdXv start ->YdVn start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices.
apply(YdXx YdXv input ctxt s0 k D Sites Updates block site caller key root arr count mark At Path Choices).
destruct Choices as[(-> & ->)|(-> & ->)];[left|right];reflexivity.
Qed.
End Qahc.
Module Qahd.
Import Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaP Qae QY QJ Qaq SiteTracker QbY QQ QG Qak QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 QY QeL QT Qak QaP QaM QnM QUM QaR Qahb Qahc QVK Qac.
Definition YdXz {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start YjN rows ->lreach YjN rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yn rows top ->Yn caller mark ->w2n top<=w2n mark<=w2n Yy -> (forall head en last ret i,reached YjN rows Yet head ->Yan tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdI(dec_clock head)Yaf en ->Ya en(strlit "index")(n2w i) ->evaluate(Yaf,en)=(Some(panSem.Return ret),last) ->YdXj last mark ->YdXR en tx rc mark i/\YdXS en tx rc mark i) /\ (forall head last,reached YjN rows Yet head ->Ya head(strlit "i")(n2w 0) ->evaluate(Yet,head)=(None,last) ->reached YjN rows YfC last ->lreach YfC last site caller ->YPS last tx rc mark n ->YPS caller tx rc mark n).
Definition YdY0 {F}(start:state 64 F):=YdXz YdXv start.
Theorem YdY1 {F} select_args(start:state 64 F):mapped start ->YdXz select_args start ->YdXu select_args start.
Proof.
intros M Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound.
destruct(Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound)as(Step&Post).
split;[|exact Post];intros head en last ret i H Active Index Small Body Ix Run Room Pair.
destruct(Step head en last ret i H Active Index Small Body Ix Run Room)as(Layout&Frame).
pose proof(reached_trans _ _ _ _ _ _ Rows H)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ AtHead(active_transaction_iteration head Active))as AtIter.
exact(YdXT en last ret tx rc mark i(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ AtIter Body))Ix Layout Frame Pair Run).
Qed.
Theorem YdY2 {F}(start:state 64 F):mapped start ->YdY0 start ->YdXu YdXv start.
Proof. exact(YdY1 YdXv start). Qed.
End Qahd.
Module Qahe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QcC QaW Qaq Qt2 QJv QaP.
Import Parameters.
Import QuF Qnj Qgb.
Import QaX QAn QcC Qav QaW QbL QuF Qt2 QaKr QJv QaKq Q2n.
Theorem YdY3 {F}(start:state 64 F):mapped start -> (forall st ls rt,reached QG.entry_call start indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt ->YcG3(set_locals ls(dec_clock st))) ->YcIK start ->forall st,reached QG.entry_call start setter_body st ->YcG3 st.
Proof.
intros M Indexed Witness st Site.
destruct setter_call_origins as(Decl&Parents).
destruct(Ygi _ _ _ Decl Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&Seen&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];[|discriminate No].
lazymatch type of Seen with reached _ _ ?stmt _=>pose proof(Yc3 _ _ _ _ _(proj1 M)Seen(eq_refl:YcEi(strlit "mpt_set")stmt=true))as Member;pose proof(proj1(List.forallb_forall _ _) (proj1 all_setter_call_classes)stmt Member)as Class;apply Bool.orb_true_iff in Class as[Idx|Other]end.
- pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Idx)as In;rewrite(proj2 all_setter_call_classes)in In.
destruct In as[Eq|[]];injection Eq as K Args;subst.
exact(Indexed u ls rt Seen Enter).
- lazymatch type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>destruct args as[|x[|a[|b[|c[|d rest]]]]];try discriminate Other;destruct x;try discriminate Other;destruct v;try discriminate Other;destruct rest;try discriminate Other;cbn[YcIJ]in Other;apply Bool.orb_true_iff in Other as[Oh|Oh];apply bool_decide_spec in Oh;destruct(Witness kind m a b c d u ltac:(auto)Seen)as(h&H&Own);exact(YcI7 u h _ a b c d ls rt(YJ _ _(proj1 M)_ _ Seen)H Own Enter)end.
Qed.
End Qahe.
Module Qahf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX QbP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QcC QaW QaJ QkH Qt2 QaP.
Import Parameters.
Import QuF Qnj QaO Qgb.
Import QaX QAn QkH QcC QaW QbL QuF Qt2 QaKp Qw7 QaKr QaKn QaKs.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import Qaw Qah QaM Qzz QcW QaTY QaKn QQ QaKu Qafb QSs QaUJ Q1E QUt QaKs QaKr Qfm.
Definition YdY4 {F}(start s:state 64 F):Prop:=exists h arr n,Ya s(strlit "m")h/\typed_root_handle s h/\Ya s(strlit "slice_arr")arr/\Ya s(strlit "n")(n2w n) /\ n<=2^32/\w2n arr+16*n<=w2n h/\Yol s arr h n/\(0<n ->Y0N start arr).
Theorem YdY5 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall init,reached QG.entry_call start YcI4 init ->YdY4 start init) ->forall s,reached QG.entry_call start Ytl s ->YdY4 start s.
Proof.
intros D start Init s Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
remember(clock start-clock s)as fuel eqn:T;revert s Site T.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct indexed_loop_sites as((Dispatch&Parents) &Sites&Route).
destruct(Ygi _ _ _ Dispatch Parents QG.entry_call start s Ytl(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _(proj1 M)At Marked)as In;rewrite Sites in In;destruct In as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeW _ _ _ _ _ _ Route(proj1 M)At)as(init&Hit&q&en& [= <-] &Decl&_& <-).
destruct(Init init Hit)as(h&arr&count&H&Tree&A&N&Cap&Room&Values&Key).
inversion Decl;subst;exists h,arr,count;split;[|split;[exact Tree|split;[|split;[|exact(conj Cap(conj Room(conj Values Key)))]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
- inversion Edge;subst.
assert(Run:evaluate(Yhm,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YE5 Yhm eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yay _ _ _ _ At)as C.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(h&arr&count&H&Tree&A&N&Cap&Room&Values&Key).
assert(Row:reached QG.entry_call start Yhm(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
match goal with G:eval before _=Some(ValWord w),NZ:w<>n2w 0|- _=>destruct(lower_true before _ _ _ G NZ)as(ix&up&Ix&U&Lt)end.
change(FLOOKUP(locals before)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya before(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcI0 start(dec_clock before)Yhm M B eq_refl Row)as(key&K&Kr&_).
destruct(initialized_execution_index_rows input ctxt s0 k D(dec_clock before)s h arr count(w2n ix)Row H Tree A N Iw Lt Cap Room Values(ex_intro _ key(conj Kr(Key ltac:(lia)key K)))Run)as(Tu&Vu).
exists h,arr,count;split;[|split;[exact Tu|split;[|split;[|exact(conj Cap(conj Room(conj Vu Key)))]]]];unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybf key Yhm eq_refl _ _ _ Run Logic.I);assumption end.
Qed.
Theorem YdY6 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall init,reached QG.entry_call start YcI4 init ->YdY4 start init) ->forall st ls rt,reached QG.entry_call start indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt ->YcG3(set_locals ls(dec_clock st)).
Proof.
intros D start Init st ls rt Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _ index_encoder_path(proj1 M)Site)as(row&Row&Path).
destruct(YkT _ _ _ _ _ index_loop_parents(proj1 M)Row eq_refl)as(head&At&Edge).
destruct(YdY5 input ctxt s0 k D Init head At)as(h&arr&n&H&Tree&_).
exact(YcID start head row st h ls rt M(Yac _ _ _ D)At H(YcIX head h(YcKB head h(structural_typed_handle head h Tree)))Edge Path Enter).
Qed.
End Qahf.
Module Qahg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG SiteTracker QJ Qaf QT QN QU Qah Qab Qaey QeL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yoy s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QSs QSc QafV QafQ Qaf5 Qb7 QQ QafW QaO9 QMb Qbg Qd1 Qah QaW.
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Theorem YdY7 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->Y7Q start ->forall entry,reached QG.entry_call start builder entry ->YdQ9 start entry.
Proof.
intros D start Sites Exec entry At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQB start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdQC start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdQg input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdQr input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdQD start c xs ls(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
exists mark,arr,n;split;[exact Fields|split;[|exact Cap]].
intros Pos key K;destruct(Order Pos)as[Before|Bound];[|exact(Bound key K)].
destruct index_row_after_init_checks as(Closed&Init&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Yfu Yea YcVZ YcVa builder=false)At)as(p&st&Mark&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVY input ctxt s0 k st builder entry D Reach Sub)as(actual&bs&Key&Bs&Earlier).
change(FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord actual))in Key.
rewrite K in Key;injection Key as<-. destruct Table as(record&tab&B&_&_&First&Last&_).
rewrite Bs in B;injection B as<-;lia.
- rewrite Eq;exact(Exec u q c xs ls To Lex Here Enter A).
Qed.
End Qahg.
Module Qahh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QhW QaTZ QUt QaKp Qeb QuI QfL Qak QG QJ QeL Qaf SiteTracker QU QT QN Qah Qb7 Qaw QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qahf Qahg QafW QaX QbH QaTj.
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Local Example index_prefix:unique_route[binding_tail;binding_tail]YcI5 builder YcI4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdY8 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->Y7Q start ->forall init,reached QG.entry_call start YcI4 init ->YdY4 start init.
Proof.
intros D start Sites Exec init At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _ index_prefix(proj1 M)At)as(entry&Visit&q&en& [= <-] &Mark&p&u& [= <-] &New&_& <-).
destruct(YdY7 input ctxt s0 k D Sites Exec entry Visit)as(mark&arr&n&Fields&Order&Fit).
pose proof Fields as(Hp&_);pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
pose proof(YfB _ _ _ _ C Mark)as Code.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_prefix C Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ installed_index_init Code New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yoy st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of At with reached _ _ _ ?st=>set(u:=st)in*end.
destruct(YcI6 start u M(Yac _ _ _ D)At)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals u)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory u a=memory entry a)by(intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia).
destruct(Ycg4 entry u mark arr n Fields Keys Old)as(Arr&N&V).
destruct Fields as(_&_&_&Small&Space&_).
exists mark,arr,n;split;[exact H|split;[|exact(conj Arr(conj N(conj Small(conj Space(conj V Order)))))]].
apply(join_indexed_root_fields u mark(YcKA u mark Owned));exact(empty_index_root_fields u mark Owned).
Qed.
End Qahh.
Module Qahi.
Import Base.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qahe Qahf Qahh QafW Qb7 QG QJ Q2n QQ Qah QN QT Qt2 QuF.
Local Opaque guestAst evaluate Yi.
Theorem YdY9 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->Y7Q start ->YcIK start ->forall st,reached QG.entry_call start setter_body st ->YcG3 st.
Proof.
intros D start Sites Exec Witness st Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(YdY3 start M(YdY6 input ctxt s0 k D(YdY8 input ctxt s0 k D Sites Exec))Witness st Site).
Qed.
End Qahi.
Module QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QG QkC QiP QBW Qtb QzD.
Local Opaque guestAst Yi evaluate.
Import QBG Qcu Qoz Q8v QZ.
Import alignment.
Import Parameters.
Import Qai.
Import Qb1 QdI Qkt.
Import SourceSemantics.
Import QgI Qbu.
Definition YdYA {F}(start:state 64 F):=forall lower,YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb6O s ->exists n,YAo 1 s=Some n.
Lemma YdYB {F}(s:state 64 F)n:YAo 1 s=Some n ->Yoe s.
Proof.
unfold YAo,YcBz;intro H.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate H;destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate H.
cbn[read_frames]in H;destruct(bool_decide(Y8(memory s)rec 16=n2w 0))eqn:K;try discriminate H.
apply bool_decide_spec in K;exists ev,rec;split;[exact E|split;[exact R|]].
unfold Yl;rewrite<-K;apply loaded_word.
Qed.
End QfF.
Module Qahj.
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
Import Qaf QU QhS QaM QaX Qa3 Qax Qa6 Qad QpZ Qbb QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QuP QaS ProtectedGlobal.
Import Qc7 QkC Qav Qbw Qbp Qfj Qls QaH8 Qke QaH7 QpZ Qbb Qab.
Lemma YdYC {F}(s u:state 64 F)name n tail hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->reached(DecCall name One(strlit "alloc")[Const n]tail)s Yga u ->exists d,reached tail d Yga u/\memory d=memory s/\Ya d name hp/\ Yn d(Yab hp n) /\w2n hp+w2n n<=w2n(Yab hp n)<=w2n Yy/\code d=Yi.
Proof.
intros C Hp Hi Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?b ?st _ _=>exact(decoder_excluded b st u C(YeP _ _ Yc1G _ _ _ _ _ _ C En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&Lookup&_)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite C in Lookup.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Lookup)as(m& [= <-] &Narg& ->).
lazymatch goal with B:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>destruct(YdX en fin n rv C Narg B)as(p&At&Room&Bound& -> &Mem&G);assert(Cf:code fin=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C))end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as<-.
eexists;split;[exact More|split;[exact Mem|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split;[unfold Yn;cbn[globals set_var set_locals];rewrite G,FLOOKUP_UPDATE;reflexivity|auto]]]].
Qed.
Lemma YdYD {F}(s u:state 64 F)name sh e tail:reached(Dec name sh e tail)s Yga u ->exists d,reached tail d Yga u/\Yj d=Yj s.
Proof.
intro Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst;eexists;split;[exact More|reflexivity].
Qed.
Lemma YdYE {F}(s u:state 64 F):code s=Yi ->reached(Seq Yga YnX)s Yga u ->s=u.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- destruct(Ya5 _ _ _ _ More)as[(_& ->)|(q&z2&Edge2&Rest)];[reflexivity|];inversion Edge2;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of Rest with reached ?b ?st _ _=>exact(decoder_excluded b st u C(YeP _ _ Yc1G _ _ _ _ _ _ C En eq_refl)Rest)end end.
+exfalso;eapply decoder_excluded;[eapply YJ;[exact C|eapply reached_child;[apply reached_root|exact Edge2]]|exact(eq_refl:excludes_site decode_mark YmR Ya1a=true)|exact Rest].
- exfalso;eapply decoder_excluded;[eapply YJ;[exact C|eapply reached_child;[apply reached_root|exact Edge]]|exact(eq_refl:excludes_site decode_mark YmR YnX=true)|exact More].
Qed.
Theorem YdYF {F}(s u:state 64 F)addr:code s=Yi ->YaK(w2n addr+8)(globals s) ->reached YD8 s Yga u ->memory u addr=memory s addr/\YaK(w2n addr+8)(globals u).
Proof.
intros C(hp&H&Low&Hi)Path.
destruct(YdYC s u _ _ _ hp C H Hi Path)as(b&B&Mb&_&Hb&Lb&Cb).
destruct(YdYC b u _ _ _ _ Cb Hb(proj2 Lb)B)as(d&D&Md&Z&Hd&Ld&CodeAtCall).
destruct Lb as(Rb&CapB);destruct Ld as(Rd&CapD);change(w2n hp+256<=w2n(Yab hp(n2w 256)))in Rb;change(w2n(Yab hp(n2w 256))+32<=w2n(Yab(Yab hp(n2w 256))(n2w 32)))in Rd.
change(reached(Seq Ya1m(Dec(strlit "si")One(Const(n2w 0))(Dec(strlit "err_code")One(Const(n2w 0))(Seq Yga YnX))))d Yga u)in D.
destruct(Ya5 _ _ _ _ D)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- exfalso;eapply decoder_excluded;[exact CodeAtCall|exact(eq_refl:excludes_site decode_mark YmR Ya1m=true)|exact More].
- lazymatch goal with E:evaluate(Ya1m,d)=(None,?m) |- _=>destruct(YQv d m(Var Local(strlit "z32")) (Const(n2w 32))_ 32 CodeAtCall Z eq_refl ltac:(vm_compute;reflexivity)ltac:(eapply N.le_trans;[exact Rd|apply N.lt_le_incl,w2n_lt])E)as(_&Gz&Mem);assert(Cz:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ E)CodeAtCall))end.
destruct(YdYD _ _ _ _ _ _ More)as(x&X&Fx).
destruct(YdYD _ _ _ _ _ _ X)as(y&Y&Fy).
assert(Cy:code y=Yi)by(exact(eq_trans(f_equal(@code 64 F)Fy)(eq_trans(f_equal(@code 64 F)Fx)Cz))).
destruct(YdYE y u Cy Y).
pose proof(eq_trans(f_equal(@memory 64 F)Fy)(f_equal(@memory 64 F)Fx))as My.
pose proof(eq_trans(f_equal(@globals 64 F)Fy)(f_equal(@globals 64 F)Fx))as Gy.
change(memory y=memory z)in My;change(globals y=globals z)in Gy;split.
+rewrite My,Mem by(left;lia);rewrite Md,Mb;reflexivity.
+rewrite Gy,Gz;eexists;split;[exact Hd|lia].
Qed.
End Qahj.
Module Qahk.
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
Import Qaf QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH7 Qfj Qbp QaH8 Qahj.
Definition YdYG(p:prog 64):=forall F root(start s u:state 64 F),code start=Yi ->reached root start p s ->reached p s Yga u ->reached root start(Seq Yga YnX)u.
Lemma YdYH a b:excludes_site decode_mark YmR a=true ->YdYG b ->YdYG(Seq a b).
Proof.
intros X B F root start s u C At Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(decoder_excluded _ _ _(YJ _ _ C _ _ At)X T)|].
eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdYI k sh e b:YdYG b ->YdYG(Dec k sh e b).
Proof.
intros B F root start s u C At Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|].
inversion E;subst;eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdYJ k sh args b:YdYG b ->YdYG(DecCall k sh(strlit "alloc")args b).
Proof.
intros B F root start s u C At Path;pose proof(YJ _ _ C _ _ At)as Cs.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|];inversion E;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of T with reached ?body ?en _ _=>exact(decoder_excluded body en u Cs(YeP _ _ Yc1G _ _ _ _ _ _ Cs En eq_refl)T)end end.
- eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdYK:YdYG(Seq Yga YnX).
Proof. intros F root start s u C At Path;rewrite<-(YdYE s u(YJ _ _ C _ _ At)Path);exact At. Qed.
Lemma YdYL:YdYG(Yh guestFn_main).
Proof. repeat first[exact YdYK|apply YdYH;[reflexivity|]|apply YdYJ|apply YdYI]. Qed.
Theorem YdYM {F}(start d c:state 64 F):code start=Yi ->reached QG.entry_call start Yga d ->evaluate(Yga,d)=(None,c) ->reached QG.entry_call start YnX c.
Proof.
intros C At Run;destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(R:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
eapply reached_child;[eapply YdYL;[exact C|exact R|exact Tail]|apply seq_right_run;exact Run].
Qed.
End Qahk.
Module Qahl.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qpa Qc7 QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qak Qd1 QcY Qea Qdr Qjb QtR.
Definition YvA(p:prog 64):=List.existsb(fun k=>YcRa k p)YuR.
Lemma YTO {F} a b(s u:state 64 F)p:YvA p=true ->List.forallb(YaF YvA YHP)(functions guestAst)=true ->code s=Yi ->YvA(Seq a b)=false ->excludes_site YvA YHP a=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros Mark Early C Off Clean Path.
destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YdYN {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YvA p=true ->reached QG.entry_call start p u ->exists buf,FLOOKUP(globals u)YaG=Some(ValWord buf) /\YaK(w2n buf+64)(globals u).
Proof.
intros M Base Mark Path.
assert(Early:List.forallb(YaF YvA YHP)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[rewrite<-Bad in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF3)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YTO YgB _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy6 entry a M0 Base Mem)as Aa.
destruct(YTO Ynl _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YTO YnR _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YTO mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YTO YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAe ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaG=Some(ValWord buf) /\YaK(w2n buf+64)(globals e)).
{ destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTR(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:Ykg(Ylf(w2n buf+64))u).
{ refine(YnQ YF3 e(w2n buf+64)Ce _ YvA ltac:(vm_compute;reflexivity)Marks Writes Floor p u T5 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yai _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qahl.
Module Qahm.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp Qan QlY QlJ QG QkC Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav.
Import alignment.
Import QtW Qan QlY QaS Qpa Qfj Qahl.
Example fork_sponge_checks:forallb(YaF YvA YKO)(functions guestAst)=true/\ forallb(YaF YvA writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdYO {F} a b(s dest:state 64 F)p:code s=Yi ->YvA(Seq a b)=false ->excludes_site YvA YKO a=true ->YvA p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 fork_sponge_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YdYP {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YvA p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdYO YgB _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdYO Ynl _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdYO YnR _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbxI entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnQ YFj c(w2n YG)Cc _ YvA(proj2 fork_sponge_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End Qahm.
Module Qahn.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qc7 QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qd1 Qahl QaKm.
Theorem YdYQ {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YvA p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaK(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaF YvA YHP)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF3)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YTO YgB _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy6 entry a M0 Base Mem)as Aa.
destruct(YTO Ynl _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YTO YnR _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YTO mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YTO YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAe ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHx d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YvA ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qahn.
Module Qaho.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QtR Qahl.
Import alignment.
Import Qahn QhO.
Theorem YdYR {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall hdr,Yya start hdr ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YvA(Seq(Ymg key 24)(YcRb key))=true)by(unfold YvA;apply existsb_exists;exists key;auto).
destruct(YdYQ start u _ M B Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaK(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intro hdr;right;intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End Qaho.
Module Qahp.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QtR Qahl Qahm QcY Qan.
Import alignment.
Import Qjb Qks.
Definition YdYS k:=keeps_key YaG Ytq(Seq(Ymg k 24)(YcRb k)).
Example target_allocation_nibble_checks:forallb YdYS YuR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdYT {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists ptr nib,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)YaG=Some(ValWord nib) /\aligned 3 ptr/\w2n nib+64<=w2n ptr/\w2n YG<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YvA(Seq(Ymg key 24)(YcRb key))=true)by(unfold YvA;apply existsb_exists;exists key;auto).
destruct(YdYN start u _ M B Chosen Reach)as(nib&Nib&nbase&NH&NLo&_).
destruct(YdYP start u _ M B Chosen Reach)as(sbase&SH&SLo&_).
unfold Yn in H;rewrite H in NH,SH;injection NH as<-;injection SH as<-.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaK(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,nib;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split].
- pose proof((proj1(forallb_forall _ _))target_allocation_nibble_checks key Member)as Q.
rewrite(Yap _ _(proj1 nibble_key_checked) (_,u) (proj1 Mu)Q _ _ Body);exact Nib.
- exact(conj Al(conj NLo SLo)).
Qed.
End Qahp.
Module Qahq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbp Qt1 QJ Qaf QT QN QY QaCe QuP QaCf Qav QG Qak Qbk Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal QsJ Qgy.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YdYU {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YBF u/\evaluate(YBF,u)=(Some(panSem.Return ret),v) /\ reached QG.entry_call start YD8 last/\Yj last=Yj v/\reached YD8 last sys s/\code last=Yi.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(YbdV _ _ 13 Yqd main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRt 13 Yqd main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y7S YD8)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Closed Y7S _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y7S,x)=(None,_) |- _=>destruct(Ydi x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YBF,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(reached_child _ _ _ _ _ _ From Edge)|split;[exact Frame|split;[exact Rest|exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]]].
Qed.
End Qahq.
Module Qahr.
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
Import QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qbp Qgs QaHx QeV Qgy QuP.
Definition YdYV(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->YIR p=true ->exists d c,reached root start Yga d/\evaluate(Yga,d)=(None,c) /\reached YnX c p u.
Lemma YdYW a b:YIR(Seq a b)=false ->excludes_site YIR YXe a=true ->YdYV b ->YdYV(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdYX k sh e b:YdYV b ->YdYV(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdYY k sh args b:YIR(DecCall k sh(strlit "alloc")args b)=false ->YdYV b ->YdYV(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _(proj1 header_excludes_system)_ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _(proj1 header_excludes_system)q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdYZ:YdYV(Seq Yga YnX).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)Yga _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem YdYa:YdYV YD8.
Proof. repeat first[exact YdYZ|apply YdYW;[reflexivity|reflexivity|]|apply YdYY;[reflexivity|]|apply YdYX]. Qed.
End Qahr.
Module Qahs.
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
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHd QaHc QaGi QaVd.
End Qahs.
Module Qaht.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD Qda QaS Qfx Qhz QtJ Qoa Qh7.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP Qcr.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qbc Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGi QaH5.
Definition YdYb {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaK(w2n scratch+64)(globals s).
Theorem YdYc {F}(s t:state 64 F)ret:mapped s ->YdYb s ->evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->YdYb t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc11(Seq(Ymg(strlit "ssz_len_chunk")32)(Seq(Ymg(strlit "ssz_offs")64)Yc12)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc11,s))as[r a]eqn:Guard in E.
pose proof(YdD _(Yb3 2)Yc11 eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YI _ _ _ _ Guard M)as Ma;destruct(YaE(Ymg(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(YaE(Ymg(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c&Second&Tail).
destruct(Ytr a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
set(scratch:=Yab hp(n2w 32))in*;pose proof(YI _ _ _ _ First Ma)as Mb.
destruct(Ytr b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2&Hi2&_&G2).
pose proof(YI _ _ _ _ Second Mb)as Mc.
assert(Floor:YaK(w2n scratch+64)(globals c))by(exists(Yab scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yap _ _ Yc14(Yc12,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(Yps _(YsV _)YNl(YbJi _)Yc12 eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End Qaht.
Module Qahu.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QlY QlJ QG QkC Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QlY Qak Qpa Qfj Qaht Qd1 Qahl QaH7.
Theorem YdYd {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->YvA p=true ->reached QG.entry_call s p u ->YdYb u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaF YvA YHP)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YTO YgB _ entry u p Mark Early C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YTO Ynl _ a u p Mark Early Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YTO YnR _ b u p Mark Early Cb eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YTO Yc18 Yc19 c u p Mark Early Cc eq_refl eq_refl T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&Pre&Post&PostSafe&Ex&NoInit&Marks&Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yap _ _ Pre(YnR,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yap _ _ Pre(Ynl,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yap _ _ Pre(YgB,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(YbxI entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:YdYb c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(64<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbM _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(YdYc(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yai _ _ Post Yc19 d p u Cz PostSafe T4));exact Sc|].
refine(YnQ Yc19 d(w2n scratch+64)Cz _ YvA ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc19 d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End Qahu.
Module Qahv.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QtR Qahl.
Import alignment.
Import Qahu QaH7.
Definition target_ssz_check k:=keeps_key(strlit "ssz_offs")Yc1C(Seq(Ymg k 24)(YcRb k)).
Example target_ssz_checks:forallb target_ssz_check YuR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdYe {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord scratch) /\w2n scratch+64<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YvA(Seq(Ymg key 24)(YcRb key))=true)by(unfold YvA;apply existsb_exists;exists key;auto).
destruct(YdYd start u _ M B Zero Chosen Reach)as(scratch&Word&hs&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaK(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct workspace_path_checks as(_&_&ClosedSSZ&_).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yap _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End Qahv.
Module Qahw.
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
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGe QfS Qa01 QaGy QaGu QaGz QJP QaH0 QaHB QgW QaVZ.
Definition YdYf input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in exists entry last ret,memory entry addr=cell/\reached QG.entry_call start Yc1R entry/\ evaluate(Yc1R,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\ Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\ FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn entry si/\ YaC0 entry base input 0(YyM input) /\ w2n scratch+32<=w2n base/\w2n base+YyM input+8<=w2n si/\w2n si<=w2n Yy/\YyM input<=134217712.
Theorem YdYg input(start s t:state 64 HostMemory)base scratch addr ret:mapped start ->reached QG.entry_call start YQE s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YQE,s)=(Some(panSem.Return ret),t) ->YdYf input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Low Below Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yck2 input base addr en z val C Hp Fit Below Al Oracle Host Dom Call)as Keep end.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaN0 input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(YbzV input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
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
split;[exact Keep|];split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End Qahw.
Module Qahx.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ QrZ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 Qa39 QaH3 QaF3 Qke Qls QrZ QaH4 QaH8 QaH9 QaH5 Qah Qaw QuU Qo8 Quy Qbp QaHC QTX Qahw QaVc.
Theorem YdYh input(start s t:state 64 HostMemory)base scratch addr ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->YdYf input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Gap Below Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Y6n YQE s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YQE a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0x(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
rewrite<-(YckK s a scratch addr(proj1 Ms)Sc Gap Pre).
exact(YdYg input start a t base scratch addr ret M Ra ltac:(unfold Yn;rewrite(Yc0w s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0w s a _(proj1 Ms)Pre);exact Sc)ltac:(lia)Below Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YdYi input(start s t:state 64 HostMemory)base scratch addr:mapped start ->reached QG.entry_call start Yga s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yga,s)=(None,t) ->YdYf input start t base scratch addr(memory s addr).
Proof.
intros M Site Hp Sc Gap Below Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yga in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ YbrL L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(YdYh input start en u base scratch addr rv M At Hp Sc Gap Below Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y5A Ya1a);[reflexivity|exact E].
Qed.
Theorem YdYj input ctxt s0 k s t base scratch addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga s ->evaluate(Yga,s)=(None,t) ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->YdYf input(set_clock k s0)t base scratch addr(memory s addr).
Proof.
intros D At Run Hp Sc Gap Below;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Yc1O start s Yga M Base eq_refl At)as(hp&Ptr&_&Fit&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1N HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybrg _ _ _ D))).
exact(YdYi input start s t base scratch addr M At Hp Sc Gap Below Fit(Yc1X _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajk _ _ _ _ At)(YamI guestAst _ s0 D))Run).
Qed.
End Qahx.
Module Qahy.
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
Import QN QT QU Qaa QaM QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa QaM Qgn Qac Qad Qae Qaa QgW QgV QsC.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHD QTX QfS QaHY QaHZ Qad Qac Qahw.
Definition YdYk input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in let np:=(base+n2w 18)%w in exists b z n ret,memory b addr=cell/\reached QG.entry_call start YXo b/\ evaluate(YXo,b)=(Some(panSem.Return ret),z) /\memory final=memory z/\ Ya b(strlit "np")np/\Ya b(strlit "nlen")n/\Ya b(strlit "si")si/\ FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn b pl/\ w2n np+w2n n<=w2n si/\w2n scratch+32<=w2n np/\w2n si+96<=w2n pl/\w2n pl<=w2n Yy/\ YaC0 b np input 18(w2n n).
Theorem YdYl input(start final:state 64 HostMemory)base scratch addr cell:mapped start ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->YdYf input start final base scratch addr cell ->YTk input=62/\YdYk input start final base scratch addr cell.
Proof.
intros M AddrLo AddrHi(en&last&ret&Incoming&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
set(n:=n2w(LENGTH input):word 64)in*;change(YyM input)with(w2n n)in*.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite<- (n2w_w2n n)at 1;apply Yo;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yc1V input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)as(First&outer&R1&E1&G1&P1&N1&Fit1&Cells1).
destruct(Yc3M start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn in*;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)as(alloc&done1&wit&R2&E2&M1&G2&P2&O&W&Fit2&Cells2).
destruct(Yc3O start alloc done1 scratch(base+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn in*;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)as(b&done2&R3&E3&M2&G3&SiRoom&Hi&Si&Np&Nlen&Min&Cells3).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yo;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaC0 b(base+n2w 18)%w input(Y4G input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yo;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j/\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j/\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yo;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(Yc3P input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3 ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[rewrite Cells3,Cells2,Cells1 by(try lia;intro Eq;apply(f_equal w2n)in Eq;rewrite ?Yo in Eq by lia;lia);exact Incoming|];split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yn;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
End Qahy.
Module Qahz.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qc7 QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qd1 Qahl.
Theorem YdYm {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YvA p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaK(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaF YvA YHP)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF3)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YTO YgB _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy6 entry a M0 Base Mem)as Aa.
destruct(YTO Ynl _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YTO YnR _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YTO mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YTO YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAe ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFK d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YvA ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qahz.
Module Qai0.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QtR Qahl.
Import alignment.
Import Qahz Qd1.
Theorem YdYn {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YvA(Seq(Ymg key 24)(YcRb key))=true)by(unfold YvA;apply existsb_exists;exists key;auto).
destruct(YdYm start u _ M B Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaK(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End Qai0.
Module Qai1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ Qaf QT QN QuP QG QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qba QsR Qag ProtectedGlobal QsJ Qgy QtR QaRZ Q8Q QTX.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import Qaho QhO QaS QaRa Qahp Qan QcY.
Theorem YdYo {F}(start s:state 64 F)key:mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->List.In key YuR ->exists p last nib, (forall hdr,Yya start hdr p) /\ FLOOKUP(globals last)YaG=Some(ValWord nib) /\ w2n nib+64<=w2n p/\ w2n YG<=w2n p/\ YaK(w2n p+24)(globals last) /\ reached YD8 last sys s/\ FLOOKUP(globals s)key=Some(ValWord p) /\ forall q probe,reached QG.entry_call start q probe ->memory probe p=memory last p ->YSX probe p.
Proof.
intros M Base Site K;destruct(Ycbm start s(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(Ycbi start u v key ret K M Base At Run)as(p&hi&Ptr&Al&Fit&Bytes&Flag).
destruct(YdYT start u v key ret K M Base At Run)as(q&nib&Q&Nib&_&Lo&Sp).
rewrite Ptr in Q;injection Q as<-.
destruct(YcRe start u v key ret K M Base At Run)as(q&Q&_&Room).
rewrite Ptr in Q;injection Q as<-.
pose proof(f_equal(@globals 64 F)Frame:globals last=globals v)as G.
destruct(YdYR start u v key ret K M Base At Run)as(q&Q&Ordered).
rewrite Ptr in Q;injection Q as<-.
exists p,last,nib;split;[exact Ordered|];rewrite G;split;[exact Nib|split;[exact Lo|split;[exact Sp|split;[exact Room|]]]];split;[exact From|split].
{ destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yai _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals last=globals v);exact Ptr. }
intros q probe Visit Kept;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Ycbj v probe p hi Al Fit(YJ _ _(proj1 M)_ _ Visit));[| | |exact Bytes|exact Flag].
- rewrite D,(YbJ _ _ _ _ At),(YbJ _ _ _ _ Visit);reflexivity.
- rewrite B,(QTX.reached_byte_order _ _ _ _ At),(QTX.reached_byte_order _ _ _ _ Visit);reflexivity.
- rewrite Kept;exact(f_equal(fun z:state 64 F=>memory z p)Frame).
Qed.
Corollary Y7b {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists last nib, (forall hdr,Yya start hdr ptr) /\ FLOOKUP(globals last)YaG=Some(ValWord nib) /\ w2n nib+64<=w2n ptr/\ w2n YG<=w2n ptr/\ YaK(w2n ptr+24)(globals last) /\ reached YD8 last sys s/\ forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory last ptr ->YSX probe ptr.
Proof.
intros M Base Site Target;destruct(YcRs start s ptr(proj1 M)Site Target)as(k&Member&Global).
destruct(YdYo start s k M Base Site Member)as(p&last&nib&Ordered&Nib&Lo&Sp&Room&Path&Ptr&Read).
rewrite Global in Ptr;injection Ptr as<-;exists last,nib;auto 10.
Qed.
End Qai1.
Module Qai2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU QsR Qag ProtectedGlobal QsJ Qgy QtR.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QhO QaRa Qan Qahq.
Import SourceSemantics.
Import Qai0 Qd1 Qai1.
Theorem YdYp {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->w2n YG<=w2n ptr/\(forall hdr,Yya start hdr ptr) /\ (forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr).
Proof.
intros M Base Site Target;destruct(Y7b start s ptr M Base Site Target)as(last&nib&Ordered&_&_&Sp&_).
split;[exact Sp|split;[exact Ordered|]].
destruct(YcRs start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdYU start s(proj1 M)Site)as(u&v&rv&post&At&Run&Visit&Frame&From&Cl).
destruct(YdYn start u v key rv K M Base At Run)as(q&Q&Order).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yai _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as<-;exact Order.
Qed.
End Qai2.
Module Qai3.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QlY QlJ QG QkC Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QlY Qak Qpa Qfj QaH7 QaHf Qd1 Qahl QaHg.
Theorem YdYq {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->YvA p=true ->reached QG.entry_call s p u ->Yc3o u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaF YvA YHP)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YTO YgB _ entry u p Mark Early C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YTO Ynl _ a u p Mark Early Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YTO YnR _ b u p Mark Early Cb eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YTO Yc18 Yc19 c u p Mark Early Cc eq_refl eq_refl T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&_&_&_&Ex&NoInit&Marks&Pure);destruct length_path_checks as(Pre&Post&PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yap _ _ Pre(YnR,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yap _ _ Pre(Ynl,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yap _ _ Pre(YgB,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(YbxI entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc3o c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbM _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(Yc3r(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yai _ _ Post Yc19 d p u Cz PostSafe T4));exact Sc|].
refine(YnQ Yc19 d(w2n scratch+32)Cz _ YvA ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc19 d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End Qai3.
Module Qai4.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QtR Qahl.
Import alignment.
Import Qai3 QaHg QaH7.
Definition target_ssz_check k:=keeps_key(strlit "ssz_len_chunk")Yc1C(Seq(Ymg k 24)(YcRb k)).
Example target_ssz_checks:forallb target_ssz_check YuR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdYr {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YvA(Seq(Ymg key 24)(YcRb key))=true)by(unfold YvA;apply existsb_exists;exists key;auto).
destruct(YdYq start u _ M B Zero Chosen Reach)as(scratch&Word&hs&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaK(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct length_path_checks as(_&ClosedSSZ&_).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yap _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End Qai4.
Module Qai5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ Qaf QT QN QY QuP QG Qaw QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qba QsR Qag ProtectedGlobal QsJ Qgy QtR QaRZ Q8Q QTX.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QaS QaRa Qac Qah Qahq Qahr Qahj Qahv QaH6 QaH7 Qke.
Import SourceSemantics.
Import Qai4 QaHg QaHf Qae Qahx Qahy QTX.
Theorem YdYs input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists d c base scratch,reached QG.entry_call start Yga d/\evaluate(Yga,d)=(None,c) /\ reached YnX c sys s/\Yn d base/\w2n scratch+64<=w2n ptr/\w2n ptr+8<=w2n base/\ (exists buf,FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) /\w2n buf+32<=w2n ptr) /\YdYk input start c base scratch ptr(memory d ptr) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory d ptr ->YSX probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
destruct(YcRs start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdYU start s(proj1 M)Site)as(u&v&rv&last&At&Run&Visit&Frame&From&Cl).
pose proof(f_equal(@globals 64 _)Frame:globals last=globals v)as G.
pose proof(path_mapped _ _ _ _ M Visit)as Ml.
destruct(YdYa _ YD8 last last s sys Ml(reached_root _ _)From eq_refl)as(d&c&To&Dec&Rest).
pose proof(reached_trans _ _ _ _ _ _ Visit To)as Rd.
destruct(Ycbi start u v key rv K M Base At Run)as(p&hi&Ptr&Al&Fit&Bytes&Flag).
assert(P:p=ptr).
{ destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yai _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),G,Ptr in Global;now injection Global. }
subst p;destruct(YcRe start u v key rv K M Base At Run)as(q&Q&_&Floor);rewrite Ptr in Q;injection Q as<-.
destruct(YdYe start u v key rv K M Base(Yc17 _ _ D)At Run)as(q&scratch&Q&S&Low);rewrite Ptr in Q;injection Q as<-.
assert(Fl:YaK(w2n ptr+8)(globals last))by(rewrite G;destruct Floor as(hp&H&L&F);exists hp;split;[exact H|lia]).
destruct(YdYF last d ptr Cl Fl To)as(Md&hp&Hp&Bnd&_).
destruct workspace_path_checks as(_&_&Closed&_).
assert(Sd:FLOOKUP(globals d)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite(proj2(Yai _ _ Closed YD8 last Yga d Cl ltac:(vm_compute;reflexivity)To)),G;exact S).
pose proof(YdYj input ctxt s0 k d c hp scratch ptr D Rd Dec Hp Sd ltac:(lia)Bnd)as WB.
destruct(YdYl input start c hp scratch ptr(memory d ptr)M ltac:(lia)Bnd WB)as(_&View).
destruct(YdYr start u v key rv K M Base(Yc3q _ _ D)At Run)as(q&buf&Q&Buf&Bounds);rewrite Ptr in Q;injection Q as<-.
destruct length_path_checks as(_&KeepBuf&_).
assert(Dbuf:FLOOKUP(globals d)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(proj2(Yai _ _ KeepBuf YD8 last Yga d Cl ltac:(vm_compute;reflexivity)To)),G;exact Buf).
assert(Cbuf:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(Yap _ _ KeepBuf(Yga,d) (proj1(path_mapped _ _ _ _ M Rd))eq_refl _ _ Dec);exact Dbuf).
exists d,c,hp,scratch;split;[exact Rd|split;[exact Dec|split;[exact Rest|split;[exact Hp|split;[exact Low|split;[exact Bnd|split;[exists buf;auto|split;[exact View|]]]]]]]].
intros q probe Reach Keep;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycbj v probe ptr hi Al Fit(YJ _ _(proj1 M)_ _ Reach));[| | |exact Bytes|exact Flag].
- rewrite Dom,(YbJ _ _ _ _ At),(YbJ _ _ _ _ Reach);reflexivity.
- rewrite Endian,(QTX.reached_byte_order _ _ _ _ At),(QTX.reached_byte_order _ _ _ _ Reach);reflexivity.
- rewrite Keep,Md;exact(f_equal(fun z:state 64 _=>memory z ptr)Frame).
Qed.
End Qai5.
Module Qai6.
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
Import QU QhS QaM QaX QaO Qa3 Qa6 Qam Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN Qdz Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QkN QaZ Qaa QU.
Import asm.
Import QaB QwZ Qdz.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qbc Qa6m.
Import Qaa Qdz Q1Z Q09 Q4e QaGM QaGN QZJ QkN Qgn QaGO.
Definition YdYt keys(p:prog 64):=forall F(s t:state 64 F)pl scratch addr,mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->Ybyl s keys ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t addr=memory s addr.
Lemma payload_protects_upper keys off e:0<off<136 ->YdYt keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybm _ _ _ _ Put))|].
eapply(Ys6 s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybg _ _ _ _ Pl));[rewrite Yo by lia;lia|exact Put|lia].
Qed.
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->YdYt keys(panLang.Store(Ybyn off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybm _ _ _ _ Put))|].
destruct(Yuq _ _ _ _ Put)as(v&V);destruct(Words k InK v V)as(w& ->).
assert(D:eval s(Ybyn off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold Ybyn;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(Yac7 _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->YdYt keys p.
Proof. intros H F s t pl scratch addr M _ _ _ _ _ E;pose proof(YdD _(Yb3 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs addr)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaO.framed k x=true) ->YdYt keys x ->YdYt keys y ->YdYt keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch addr M P Sc Before Fit W E;destruct(Ya2 _ _ _ _ E)as(u&H&T).
destruct(X F s u pl scratch addr M P Sc Before Fit W H)as(G&Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybf k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:Ybyl u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch addr(YI _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt&M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->YdYt(k::keys)body ->YdYt keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch addr M P Sc Below Fit W E;destruct(YdW _ _ _ _ _ _ E)as(v&u&Ev&Body& ->).
destruct(Yxx s op args v Ev)as(w& ->).
assert(Wb:Ybyl(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as<-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as<-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch addr M(Yat _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Theorem YdYu:YdYt[]Ybyp.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|apply payload_protects_upper;lia|apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|apply payload_readonly;vm_compute;reflexivity].
Qed.
End Qai6.
Module Qai7.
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
Import QU QhS Qdc QaM QaX Qa3 Qax Qa6 Qam Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qet QaN Qdz QkB Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ Qaa QU.
Import asm.
Import QwZ Qdz.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Qdz Q1Z Q09 Q4e QaGM QaGN QZJ Qgn QaGP.
Definition YdYv(p:prog 64):=forall F(s t:state 64 F)pl addr ret,mapped s ->Ya s(strlit "pl")pl ->w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Lemma payload_return_base:YdYv(panLang.Return(loc "pl")).
Proof. intros F s t pl addr ret M P Below Fit E;pose proof(YuE _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as<-;apply YM2 in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl addr:mapped s ->Ya s(strlit "pl")pl ->w2n addr<=w2n pl ->0<off<136 ->w2n pl+136<dimword 64 ->evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl/\memory t addr=memory s addr.
Proof.
intros M P Below O Fit Put;split;[unfold Ya;rewrite(proj1(Ybm _ _ _ _ Put));exact P|].
apply(Ys6 s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybg _ _ _ _ P));[rewrite Yo by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->YdYv p ->YdYv(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl addr ret M P Below Fit E;destruct(YcV _ _ _ _ _ _ E)as(u&Put&End).
destruct(payload_upper_step off e s u pl addr M P Below Off Fit Put)as(Pu&W).
destruct(Tail F u t pl addr ret(YI _ _ _ _ Put M)Pu Below Fit End);split;congruence.
Qed.
Example installed_payload_upper:YdYv Ybys.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Lemma YdYw:YdYv Ybyt.
Proof.
intros F s t pl addr ret M P Below Fit E;destruct(YcV _ _ _ _ _ _ E)as(u&Put&Rest);destruct(YcV _ _ _ _ _ _ Rest)as(v&Put2&Bind).
destruct(payload_upper_step 32 _ s u pl addr M P Below ltac:(lia)Fit Put)as(Pu&Wu);pose proof(YI _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl addr Mu Pu Below ltac:(lia)Fit Put2)as(Pv&Wv);pose proof(YI _ _ _ _ Put2 Mu)as Mv.
destruct(Ybc _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(Ybyk st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(Ybys,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YI _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl addr ret Mb Pb Below Fit Tail)as(Eq&W).
split;[exact Eq|change(memory last addr=memory s addr);rewrite W;change(memory z addr=memory s addr);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End Qai7.
Module Qai8.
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
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB Qhz QtJ Qcx Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q28 Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM Qai6 Qai7 QaGQ.
Theorem YdYx {F}(start s t:state 64 F)pl scratch hp addr ret:mapped start ->reached QG.entry_call start Ybyg s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr<=w2n pl ->Yn s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->evaluate(Ybyg,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yhd _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b&last&Path&R&Slots&Run).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YdYu F s pre pl scratch addr Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G&W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ R Run)as(vs&pc&ls&rt&val&z&last2&Args&Look&Visit&Call&Rc&Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Yby8,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Ybye start st z val hp M Mb Visit Hb ltac:(lia)Call addr ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pb]);destruct(YdYw F bound last2 pl addr ret(path_mapped _ _ _ _ M Rc)P ltac:(lia)Small Body)as(Out&End)end.
destruct(Ysl _ _ _ _ _ Path _ _ Run)as(final&Run2&D);rewrite E in Run2;injection Run2 as<-.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs2&pc2&ls2&rt2&v2&z2&last3&Args2&Look2&Call2&Body2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Mb),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Body in Body2;injection Body2 as<-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z addr=memory s addr);rewrite Keep;change(memory b addr=memory s addr);rewrite<-Mem;exact W].
Qed.
End Qai8.
Module Qai9.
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
Import QU QhS Qdc QaM QaX QaO Qa3 Qax Qa6 Qad Qam Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN QaI QaD Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QfI Qbc Qa6m.
Import Q1Z Q09 Q4e QZJ Qgn QaGQ QaGN QaGM QgV QTX QaVv.
Import GasLimit.
Import Qai8.
Theorem YdYy {F}(start s t:state 64 F)raw pl scratch addr ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->Ya s(strlit "p")raw ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n pl ->w2n pl<=w2n Yy ->evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Proof.
intros M Site P Hp Sc Below Gap Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq Ybxy tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE Ybxy tail s t ret eq_refl E)as(a&Gate&Rest).
pose proof(YdD _(YtZ 3)Ybxy eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(Yzj _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs&pc&ls&rt&val&z&end_&Args&Look&Visit&Alloc&Bound&Stores).
injection Args as<-;pose proof(YI _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdX st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn a h)in Ptr;unfold Yn in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yab pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaT.
assert(Raw:Ya b(strlit "p")raw)by(apply Yat;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaO.Ybf(strlit "p")Ybxy eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcV _ _ _ _ _ _ Stores)as(u&Put&End).
pose proof(Ybg b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbQ b u _(loc "p")pl raw Dest Raw Put)as(_&Cell&Other).
destruct(Ybm _ _ _ _ Put)as(L&G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136)))=globals s|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start Ybyg u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Su).
assert(Ru:Ya u(strlit "p")raw)by(unfold Ya;rewrite L;exact Raw).
assert(Old:memory u addr=memory s addr).
{ rewrite Other by(intro Eq;subst;lia);change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun m=>m addr)(f_equal fst Data:memory a=memory s)). }
destruct(YdYx start u end_ pl scratch(Yab pl(n2w 136))addr ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)ltac:(lia)ltac:(unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv&W).
destruct(Ybc _ _ _ _ _ _ _ _ Rest)as(args2&body2&loc2&sh2&val2&end2&final&Args2&Look2&Call2&Tail2& ->).
injection Args2 as<-;unfold lookup_code in Look2;rewrite(proj1 Ma),YeA in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as<- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as<-;split;[exact Rv|exact(eq_trans W Old)].
Qed.
End Qai9.
Module QaiA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM Qgn QaN Qdc QaI Qbe Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QQ Qae Qad QG.
Import lemmas.
Import QaLH QaLI QaGX QJP Qac Qa2 ProtectedGlobal.
Import GasLimit.
Import QaLJ QaGr QgV Qai9.
Theorem YdYz {F}(start s t:state 64 F)si pl scratch raw n addr ret:mapped start ->reached QG.entry_call start YQH s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Y8D=Some[ValWord raw;ValWord n] ->evaluate(YQH,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Site Si H Sc Low Old Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJM _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Y3e pl)+32=w2n pl)by(apply YcJL;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(YdYy start entry z raw pl scratch addr val M Visit eq_refl H Sc ltac:(lia)ltac:(lia)Hi Call)as(_&Written).
destruct(YcJJ start entry z pl(Y3e pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcV _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybg inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbQ inst u _(loc "pl")si pl Dest(YaT _ _ _)Put)as(_&W&Rest).
destruct(Ybm _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbN(strlit "ssz_offs")_(YbK(strlit "ssz_offs")6)YcJE eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start YbzD u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Frame:memory last addr=memory u addr).
{ apply(Yc0O F start u last si addr scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|left;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last addr=memory s addr);rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End QaiA.
Module QaiB.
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
Import QN QT QU Qaa QaM Qdc Qbe QJ QQ Qad QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn QaHA Qac Qad Qae QaGY Qaa QgV QsC.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qad QaVu QaGX QaM Qcx QaGZ Qgn QaHA Qac.
Local Opaque guestAst evaluate_decls.
Import QaiA Qahy.
Theorem YdZ0 input start final base scratch addr cell:mapped start ->YdYk input start final base scratch addr cell ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->memory final addr=cell.
Proof.
intros M(s&t&len&ret&Incoming&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)Low Old BaseHi.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yab si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Yc1P _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yxx _ _ _ _ V0)as(lo& ->).
destruct(Yc1P _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yxx _ _ _ _ V1)as(vh& ->).
destruct(Yc1P _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yxx _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(Yckr start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaT)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(Yhd _ _ _ _ YbzL _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&_).
destruct(YbzK b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaT)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Y8D=Some[ValWord raw;ValWord n]).
{ cbn[Y8D extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yo;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yn c pl)by(unfold Yn;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yo;change(w2n Yy)with 2952790016 in BaseHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(YdYz start c t2 si pl scratch raw n addr ret M Rc Sic Hc ScC Low ltac:(lia)Sep Cap Size Args Ec)as W.
rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2),W,Keep by lia;exact Incoming.
Qed.
End QaiB.
Module QaiC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG Qaw QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU ProtectedGlobal QsJ Qgy Q8Q.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QaRa Qah Qahq Qke.
Import SourceSemantics.
Import Qae Qai5 QaiB QaH9.
Theorem YdZ1 input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists d c base scratch,Yn d base/\w2n ptr+8<=w2n base/\FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr/\reached QG.entry_call start Yga d/\evaluate(Yga,d)=(None,c) /\reached YnX c sys s/\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory c ptr ->YSX probe ptr).
Proof.
intros D start Site Target.
destruct(YdYs input ctxt s0 k s ptr D Site Target)as(d&c&hp&scratch&Rd&Dec&Rest&H&Low&Before& (buf&Buf&Bound) &View&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Yc1O start d Yga M(Yac _ _ _ D)eq_refl Rd)as(h&Ptr&_&Fit&_).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YdZ0 input start c hp scratch ptr(memory d ptr)M View ltac:(lia)Before Fit)as Frame.
exists d,c,hp,buf;split;[exact H|split;[exact Before|split;[exact Buf|split;[exact Bound|]]]];split;[exact Rd|split;[exact Dec|split;[exact Rest|]]];intros q probe At Word;apply(Test q probe At);exact(eq_trans Word Frame).
Qed.
End QaiC.
Module QaiD.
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
Import QN QT QU QaM Qbe QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QwZ QaHG QQ QtJ QaHI Qhz QaD Qar.
Import Parameters.
Import QaD ProtectedGlobal.
Import alignment.
Import QaHF QaHG QaVm QlY Qag.
Local Opaque guestAst evaluate functions.
Import QaVn Qks QaVo Qbg QaNG.
Theorem YdZ2 {F}(s u:state 64 F)p si pl high st pad out:mapped s ->YrB s high st pad out ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->reached QaHF.attempt_validation s p u ->Yea p=true ->exists v,reached QaHG.headers_after v p u/\mapped v/\YrB v high st pad out/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M((hp&fp&sp&P&O) & (other&Ptr&Floor&Cap) &St&Pad&Out)Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycko s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaI en hp fp sp)by(unfold YaI;rewrite G;exact P).
pose proof(fun a L R Top=>Yckm en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
split;[etransitivity;[exact(Yap _ _ Ts(_,en) (proj1 Me)Ks _ _ Run)|cbn[snd];rewrite G;exact St]|].
split;[etransitivity;[exact(Yap _ _ Tp(_,en) (proj1 Me)Kp _ _ Run)|cbn[snd];rewrite G;exact Pad]|].
etransitivity;[exact(Yap _ _(proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me)eq_refl _ _ Run)|cbn[snd];rewrite G;exact Out]. }
split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
intros a Lst Lpad High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End QaiD.
Module QaiE.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QQ QaZ Qaa QZ QJ QaN9.
Import alignment.
Import QaNG QaNH Qbp Qav Qbg QaVG Qhe.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:code s=Yi ->Yea p=true ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q(set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(pc&b&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeP _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Import QaW8.
Theorem YdZ3 {F}(s u:state 64 F)si n m low high st pad out p:mapped s ->YrB s high st pad out ->Ya s(strlit "si")si ->Yl s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yl s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->low<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcQf(strlit "nodedb"))s p u ->Yea p=true ->exists z,reached YcQt z p u/\mapped z/\YrB z high st pad out/\ (forall a,low<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\ (forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Bound Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Mark Path)as(pc&ls&rt&ret&t&Site&Run&Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcQs s t si 40 n low high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yl b si 64=panSem.Word(n2w m)).
{ unfold Yl;rewrite Keep;[exact M0| |];rewrite Yo by lia;lia. }
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Mark Rest)as(q&ls2&rt2&rv&last&Call&End&Tail).
destruct(YcQs b last si 56 m low high st pad out(strlit "codedb")q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)as(Mz&Wz&Kept&Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End QaiE.
Module QaiF.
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
Import QN QT QU Qaa QaM QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac QaD Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qke QaHb Qah Qaw QaHg Qag QaZ QaUj QaUk QaHx QaS.
Local Opaque guestAst evaluate_decls.
Import QaUl QaHe QaUo Qcr Qan Qar QaUt Qks Qag QaD QaVF QaV9 QaVG QaVH Qbg Qd1 QaHE QaYp Qgu QaVk QlG.
Theorem YdZ4 input ctxt s0 k d c p u addr base buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yga d ->evaluate(Yga,d)=(None,c) ->reached YnX c p u ->Yea p=true ->Yn d base ->w2n addr+8<=w2n base ->FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) ->w2n buf+32<=w2n addr -> (forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n addr) ->exists si pl fin key b,memory b addr=memory c addr/\w2n addr+16<=w2n si/\Yif start si/\reached attempt_body b p u/\mapped b/\YaK(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YcwH(memory b)pl/\Yci2 b pl fin/\YZ b/\Yb6 b Yc1 Yc0 YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n addr) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark Hbase AddrHi Buf AddrLo Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciL input ctxt s0 k d c D At Dec)as(base0&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
unfold Yn in Hbase,Hp;rewrite Hbase in Hp;injection Hp as<-.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(Ycgm input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
pose proof Hbase as Hp;unfold Yn in Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(YciS c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ycgp h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(Ycgn _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3n input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Ych5 start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc3Z input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YyI _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(Ycii _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
rewrite Buf in Sc;injection Sc as<-.
exists si,pl,fin,key,b;split;[rewrite MemB,Saved by lia;reflexivity|split;[lia|]];split.
{ intros ws Hw;destruct(Yckk start d Yga M Base(YHh _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yn in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcwJ input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YcwK(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yo by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yci3 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaI in*;rewrite Gb;exact AtArena|split;[unfold Yb6 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFN start d Yga M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(Yga,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yai _ _(proj1 mpt_scratch_checks)YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|exact(Order out Init)].
+destruct(YchI input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(YchI input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yo;pose proof(w2n_lt fin);lia);auto.
Qed.
End QaiF.
Module QaiG.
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
Import QN QT QU Qaa QaM QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qke Qah Qaw QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaV9 Qbg QaVo QaW7 QaW9 Qa7 QaNG QaYq QY Qahk Qai2 QaiC Qfi Qgy QaW QaiD QaiE QaiF Q8Q QhO.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Example decoded_path_to_initialized_tail:Yfu Yea YIR YOX YnX=true/\YeM Yea YnX=[YeH].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdZ5 input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists u si pl(fin bs:word 64),reached QG.entry_call start YeH u/\reached YeH u sys s/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\ memory u si=Word pl/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\ YaK(w2n fin)(globals u) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ w2n fin<=w2n bs/\(forall hdr,Yya start hdr ptr) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory u ptr ->YSX probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YdYp start s ptr M(Qaw.Yac _ _ _ D)Site Target)as(Sp&Ordered&HashOrder).
destruct(YdZ1 input ctxt s0 k s ptr D Site Target)as(d&c&base&buf&Hp&Before&Buf&Below&At&Run&AfterDecode&Test).
pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mc.
destruct system_entry_after_state_init as(Closed&_&Bad).
destruct decoded_path_to_initialized_tail as(Safe&Unique).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 Mc)Safe Bad AfterDecode)as(q&u&Mk&Suffix&From).
pose proof(Yc3 Yea YnX c u q(proj1 Mc)Suffix Mk)as Member;rewrite Unique in Member;destruct Member as[<-|[]].
destruct(YdZ4 input ctxt s0 k d c _ u ptr base buf D At Run Suffix Mk Hp Before Buf Below HashOrder)as(si&pl&fin&key&b&Old&PtrSi&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(Yckn b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YrB v(w2n fin)Yc1 Yc0 out)by(unfold YrB;change(YrB b(w2n fin)Yc1 Yc0 out);unfold YrB;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YdZ2 v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(YclR h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a ltac:(lia)ltac:(lia)B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
destruct(YdZ3 db u si n m(w2n ptr)_ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(YcwN z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(YclT z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(YclU last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by(assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia);rewrite Kz by lia;apply Slots;lia. }
pose proof(YdYM start d c(proj1 M)At Run)as Rc.
exists u,si,pl,fin,bs;split;[exact(reached_trans _ _ _ _ _ _ Rc Suffix)|];split;[exact From|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]]]].
split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact Size|split;[exact Fl|split;[exact Bstate|split;[exact Bfloor|split;[exact Ordered|]]]]]]]].
intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq,Keep by lia;exact Old.
Qed.
End QaiG.
Module QaiH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgy QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcH QgD Qhf QhO Qfm Qan QaX7 QaV9 QaX9 Qgr Qd1 QaYp QaYr QaiG Q8Q.
Theorem YdZ6 input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists h hdr si pl key bs arr n,w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\(forall hdr,Yya start hdr ptr) /\(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory h ptr ->YSX probe ptr) /\reached QG.entry_call start Yyo h/\ reached Yyo h(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\YcB h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\ w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YcwH(memory h)pl/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yol h arr hdr n.
Proof.
intros D start Root Target;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdZ5 input ctxt s0 k sys ptr D Root Target)as(st&si0&pl0&cap0&bs0&Reach&From&Si0&Pl0&_&Sp&PtrSi&_&_&_&_&_&Ordered&Test).
destruct(YcTf input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(YcoO input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(YcwO input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycoa st sys pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
unfold Ya in Si0;rewrite Si in Si0;injection Si0 as<-.
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Sp|split;[exact PtrSi|split;[exact Ordered|split;[intros q probe At Eq;apply(Test q probe At);now rewrite Eq,Mem|]]]];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqi st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yn in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(YcoW st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QaiH.
Module QaiI.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ Qgy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qdh QcH Qg5 Qef Qbp Qac Qak QeV Qhf Qan QaJ QiL Qcv QaZ5 QaZ6 QaiH Q8Q.
Theorem YdZ7 input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaK(w2n hp)(globals out) /\YcB out hp/\reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YSX probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZ6 input ctxt s0 k sys ptr D Root Target)as(h&hp&si&pl&key&bs&arr&n&Sp&PtrSi&Ordered&Test&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(Ycwt input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yn in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaU _ _(proj1 header_excludes_system)Ygo(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Ygo,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(At:reached QG.entry_call start Ygo entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(Yay _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
destruct(memory h ptr)as[first]eqn:A;destruct(memory h(ptr+n2w 8)%w)as[second]eqn:B.
pose proof(proj1(Ycwq input ctxt s0 k entry fin hp si pl arr n ret lower ptr first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])Sp ltac:(lia) (Ordered hp)Prior Saved Run ltac:(lia)))as Held.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)).
exists out,si,pl,bs,hp;split;[exact(Ycou entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|split;[exact(Ycot input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|]];split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[|]]]]]]].
+change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(Ygo,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs.
+intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq;exact Held.
Qed.
End QaiI.
Module QaiJ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QcH Qg5 Qac Qhf Qan Qar QiT QiU Qho QaD Qgr QaiI Q8Q.
Theorem YdZ8 input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists out(si pl bs hp:word 64),YZ out/\YaK(w2n hp)(globals out) /\YcB out hp/\reached QG.entry_call start Yny out/\reached Yny out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YSX probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZ7 input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(out&si&pl&bs&hdr&Floor&Tab&At&End&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip Yp7)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(YcoY panLang.Skip Yp7 out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ycr1 start out sys hdr lower M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(Ycr4 start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yai _ _(proj1 block_pointer_after_init)Yny last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,si,pl,bs,hdr;split;[exact Al|];split;[exact Fl|split;[exact Tl|split;[exact Reach|split;[exact Tail|]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bend|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kl,Kv;try reflexivity;lia.
Qed.
End QaiJ.
Module QaiK.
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
Import QT QN Qae Qad QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QlY Qav Qpa Qc7 QaS Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbp QG Qd1 Qfj QlG Qeq Qahl.
Definition YdZ9(f:funname):=bool_decide(f=strlit "u256_ws_init") ||YHP f.
Example workspace_excludes_system_target:List.forallb(YaF YvA YdZ9)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdZA {F} b(s u:state 64 F)p:code s=Yi ->YvA p=true ->reached(Seq Ybf7 b)s p u ->exists t,evaluate(Ybf7,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _ workspace_excludes_system_target Ybf7 _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem YdZB {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->YvA p=true ->reached QG.entry_call start p u ->exists ws,Yn(YcJ start)ws/\FLOOKUP(globals u)Yib=Some(ValWord ws) /\YaK(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;assert(Early:List.forallb(YaF YvA YHP)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF3)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YTO YgB _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy6 entry a M0 Base Mem)as Aa.
destruct(YTO Ynl _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YTO YnR _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YTO mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YTO YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
pose proof(YI _ _ _ _ Mpt Md)as Me.
change(reached(Seq Ybf7 after_workspace)e p u)in T5.
destruct(YdZA _ e u p(proj1 Me)Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y07,a)=(None,e))by(unfold Y07;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(YbfB _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yib=Some(ValWord(n2w 0))).
{ rewrite(YbfC Y07 _ _(proj1 Ma)eq_refl Before),(YbfC YgB entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybf9 e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(YI _ _ _ _ Init Me)as Mf.
refine(YnQ after_workspace f(w2n ws+640)(proj1 Mf)_ YvA ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yab ws(n2w 640));auto)p u T6 Mark).
intros z y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct z;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaiK.
Module QaiL.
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
Import QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QtR Qahl.
Import alignment.
Import Qeq QaiK Qd1.
Theorem YdZC {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,Yn(YcJ start)out ->w2n out+640<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YvA(Seq(Ymg key 24)(YcRb key))=true)by(unfold YvA;apply existsb_exists;exists key;auto).
destruct(YdZB start u _ M B Zero Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaK(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;unfold Yn in Installed,Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End QaiL.
Module QaiM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU QsR Qag ProtectedGlobal QsJ Qgy QtR.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QaRa Qahq.
Import SourceSemantics.
Import Qae QaiL Qeq Qd1 Qai1.
Theorem YdZD {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr -> (forall out,Yn(YcJ start)out ->w2n out+640<=w2n ptr).
Proof.
intros M Base Zero Site Target;destruct(YcRs start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdYU start s(proj1 M)Site)as(u&v&rv&post&At&Run&Visit&Frame&From&Cl).
destruct(YdZC start u v key rv K M Base Zero At Run)as(q&Q&Order).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yai _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as<-;exact Order.
Qed.
End QaiM.
Module QaiN.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdm Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QcH Qbp Qac Qak QeV Qhf Qan QaD Qgr QiR Qim QaA QlG QaZ9 QaY2 QaiJ QaiM Q8Q.
Theorem YdZE input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaK(w2n hp)(globals out) /\YcB out hp/\reached QG.entry_call start YoD out/\reached YoD out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YSX probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZ8 input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (hp&fp&sp&P&O) & (floor&Heap&Low&High) &T&Visit&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&B&Test).
rewrite(proj1 P)in Heap;injection Heap as<-.
pose proof(YdZD start sys ptr M(Yac _ _ _ D) (YHh _ _ D)Root Target)as Digit.
destruct(Ycwz start s Yny M(Yac _ _ _ D) (YHh _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrH start s M(Yac _ _ _ D)Visit)as Sc.
change(reached(Seq YIV YoD)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YIV _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YIV,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxR,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxR en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Normal)]]. }
assert(Writes:YcrC en ws)by(exact(YctE start en ws M At W)).
destruct(YcrD en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(YcrE en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),si,pl,bs,hdr;split;[exact Floor|split;[exact Tout|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
split;[exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split]]]]]].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(YxR,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QaiN.
Module QaiO.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbx Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QcH Qac Qhf Qan QaJ QaD QiM Qh9 Qia Qbo Qcx QeE Qbx Qag Qda Qdb Qgr QaiN Q8Q.
Theorem YdZF input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaK(w2n hp)(globals out) /\YcB out hp/\reached QG.entry_call start Yzy out/\reached Yzy out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YSX probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZE input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (floor&Ptr&Low&High) &Table&Site&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctI start s lower M(Yac _ _ _ D)Prior Saved Site ltac:(pose proof(Yay _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YctG _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdH _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y49)YoD s Yzy t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavI,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y49(YkZ "execute_block")YavH Yzy)by(exact(proj2(proj2 U))).
rewrite(Ym5 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(YavF _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(YkZ "execute_block")YoD,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(YcpW s last hp fp sp Ms P O Run);lia).
exists t,si,pl,bs,hdr;split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yps _(YsV _)_(YbJj _) (before_mark(YkZ "execute_block")YoD)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqi s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[rewrite Gbs;exact Bs|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QaiO.
Module QaiP.
Import Qab Qdc Qai.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ Qgy QbH QaX QG.
Import SourceSemantics.
Import Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcH Qbp Qak Qhf Qan QaD QbY QeV Qcb QaM.
Import extra.
Import QaiO Q8Q.
Theorem YdZG input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaK(w2n hp)(globals out) /\YcB out hp/\reached QG.entry_call start Yas out/\reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys/\ w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YSX probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZF input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr&Floor&T&Visit&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq Yo6 YavK)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi8,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yi8 entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(p1&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad&_)|(p2&u2&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?out _ _=>exists out,si,pl,bs,hdr end;split;[exact Floor|split;[exact T|split;[eapply reached_child;[eapply reached_child;[exact At|exact E1]|exact E2]|split;[exact R2|]]]].
split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bs|exact Test]]]]]].
- pose proof(YaU _ _(proj1 header_excludes_system)YavK _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaiP.
Module QaiQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU QcH Qbp Qac Qhf Qan QaJ Qar QbY QeV QaY5 Qcb Qci Qai QBy Qtb QaZD.
Import alignment.
Import QaiP Q8Q.
Theorem YdZH input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists t(hdr bo hp fp sp bs:word 64),reached QG.entry_call start YsO t/\reached YsO t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaI t hp fp sp/\YbA hp fp sp/\YcB t hdr/\w2n ptr+16<=w2n bs/\w2n bs<=w2n hdr/\w2n YG<=w2n ptr/\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory t ptr ->YSX probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(YdZG input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)as(s&si&pl&bs&hdr&Floor&T&At&R2&Front&PtrSi&Gap&PlHi&Below&Bs&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yac _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtK(Seq Yqw YsO))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtK _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yqw _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtK,_)=(None,_),B:evaluate(Yqw,_)=(None,_) |- _=>destruct(YctX _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);destruct(YcxB _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
eexists t,hdr,bo,_,fp,sp,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|].
split;[exact R4|split;[exact Bo|split;[exact Low|split;[exact Room|split;[exact Pa|split;[exact Oa|split;[exact Tab|split;[lia|split;[exact Below|split;[exact Front|]]]]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QaiQ.
Module QJk.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QIS QaW QbH.
Section UniqueExecution.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Hypothesis closed:forallb(YaF mark outside)(functions guestAst)=true.
Context {F:Type}.
Inductive focused(p:prog 64)(s:state 64 F):prog 64->state 64 F->Prop:= |focus_here:focused p s p s|focus_next q t r u:mark p=false ->YdWv mark outside p=true ->child_run p s q t ->off q=false ->focused q t r u ->focused p s r u.
Lemma YdZI p s a x q t:focused p s a x ->mark a=false ->YdWv mark outside a=true ->child_run a x q t ->off q=false ->focused p s q t.
Proof. intro Path;induction Path;intros;[eapply focus_next;eauto;constructor|eapply focus_next;eauto]. Qed.
Lemma YVJ root start p s:code start=Yi -> (forall q u,reached root start q u ->separated mark outside q=true) ->reached root start p s ->off p=false ->focused root start p s.
Proof.
intros C Check At;induction At as[|a x q t Before IH Edge];intros Live;[constructor|].
pose proof(YJ _ _ C _ _ Before)as Cx.
assert(P:off a=false)by(destruct(off a)eqn:A;[assert(Dead:off q=true)by(exact(YAN mark outside closed _ _ _ _ Cx Edge A));congruence|reflexivity]).
pose proof(Check _ _ Before)as Safe;unfold separated in Safe;destruct(mark a)eqn:Mark.
- assert(Dead:off q=true)by(exact(YdWw mark outside closed _ _ _ _ Cx Safe Edge));congruence.
- exact(YdZI _ _ _ _ _ _(IH P)Mark Safe Edge Live).
Qed.
Lemma YdZJ p s q t:focused p s q t ->mark q=true ->code s=Yi ->forall r u,focused p s r u ->mark r=true ->q=r/\t=u.
Proof.
intro A;induction A as[p s|p s a x q t M Choice Edge Live More IH];intros End C r u B Other;inversion B;subst;try solve[congruence|auto].
match goal with E:child_run p s ?b ?y,L:off ?b=false|- _=>destruct(YdWy mark outside closed p s a x b y C Choice Edge E Live L)as[Eq St];subst end.
eapply IH;[exact End|exact(YfB _ _ _ _ C Edge)|eassumption|exact Other].
Qed.
Theorem YdZK root(start:state 64 F)p s t:code start=Yi ->YeM(fun a=>negb(separated mark outside a))root=[] ->mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros C Static Mark A B.
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(separated mark outside a)eqn:Q;[reflexivity|].
assert(Bad:negb(separated mark outside a)=true)by(now rewrite Q).
pose proof(Yc3(fun z=>negb(separated mark outside z))_ _ _ _ C V Bad)as In;rewrite Static in In;contradiction. }
assert(Live:off p=false)by(destruct p;cbn[off excludes_site];rewrite Mark;reflexivity).
exact(proj2(YdZJ _ _ _ _(YVJ _ _ _ _ C All A Live)Mark C _ _(YVJ _ _ _ _ C All B Live)Mark)).
Qed.
End UniqueExecution.
End QJk.
Module Qk7.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import QIS QJk QG Qb8 QP0.
Theorem Yfo {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start YaO s ->reached QG.entry_call start YaO t ->s=t.
Proof. intros C A B;destruct beacon_unique_check as[Closed Static];exact(YdZK _ _ Closed QG.entry_call start YaO s t C Static eq_refl A B). Qed.
End Qk7.
Module Q61.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qbp Qac Qhf QaJ QbY QeV QhF Qb8 Qi9 Qgd QaiQ Q8Q.
Theorem Y0O input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b,reached QG.entry_call start YaO b/\reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory b ptr ->YSX probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(YdZH input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&bs&At&From&Bo&Low&Room&P&O&Tab&Before&Below&Front&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YJL s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(YcxA _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctf start b lower M(Yac _ _ _ D)Prior Saved Full ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPn _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPn,_)=(None,_) |- _=>destruct(YcxE _ _ _ Mb A(proj1(proj2(proj2 Kept)))H)as(Builder&lo&Limit&Pt&Bt&Kt)end.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
lazymatch type of End with reached _ ?t _ _=>exists t end;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|split;[exact End|]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kt,Keep;try reflexivity;lia.
Qed.
End Q61.
Module Q2A.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf QbY Qb8 Q8Q Qk7 Q61 Qab.
Theorem YdZL input ctxt s0 k first lower ptr b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)first ->Yj first=Yj b ->Ya first(strlit "target")ptr ->lower<=clock first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory first ptr ->YSX probe ptr.
Proof.
intros D start At Hit Frame Target Cut Prior Saved.
destruct(Y0O input ctxt s0 k first lower ptr D(reached_trans _ _ _ _ _ _ At Hit)Target Cut Prior Saved)as(other&Other&Rest&Word).
assert(other=b)by(exact(Yfo start other b(evaluate_decls_functions _ guestAst s0 D)Other At));subst other.
intros q probe Reach Eq;apply(Word q probe Reach);rewrite Eq;exact(f_equal(fun st:state 64 _=>memory st ptr)Frame).
Qed.
End Q2A.
Module QaiR.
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
Import QG QN QT QJ QQ Qae QaT Qa0 Qc4 QaL QpL QeF Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr QxE QaX Qai QeS QaYN QaYP.
Import QjO.
Theorem YdZM {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya second(strlit "addr")target ->evaluate(Yec 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->112<=w2n owner ->88<=w2n target ->w2n target+8<=w2n owner ->memory done_ target=memory sys target.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ytx start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(YcuU start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
pose proof(YcuY start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yj second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
assert(F2:older_words second done_ base).
{ apply(YcuP second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yj second)hp);rewrite Frame;exact H|change(Yao(Yj second)base 8 src);rewrite Frame;exact Slot|change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_&_&_&K0);destruct F1 as(_&_&_&K1).
rewrite(F2 target Above Below);change(memory(Yj second)target=memory sys target);rewrite Frame;change(memory after target=memory sys target).
rewrite(K1 target Above Below);change(memory(Yj mark)target=memory sys target);rewrite E;exact(K0 target Above Below).
Qed.
End QaiR.
Module QaiS.
Import Qay QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8.
Import alignment.
Import QbG Qcq QbL QMM QsJ QsR Qbk Qy0 QxE QAz QcX QaiR.
Theorem YdZN input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGU sys bs pl rows n bo arr ->exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya3 st bs pl rows n bo arr tx log builder/\exists result,Yj result=Yj last/\Yd68 sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd69 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M(Yac _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YcuQ _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(Gs:Ya3 second bs pl rows n bo arr tx log builder)by(change(Ya3(Yj second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd66 second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st target=memory sys target)by(exact(YdZM start sys mid mark after second st target lower tx h M(Yac _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(ex_intro _ result(conj Final Cont)))))))))).
Qed.
End QaiS.
Module QaiT.
Import Qas QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qa5.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qac Qhf Qan Qag QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import QbG Qcq Qhp QhG QcY QcX.
Import alignment.
Import QvQ Qj9 Qai1 Qjb QuP Qa5.
Theorem YdZO input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ya sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yj last)target=memory st target);now rewrite Eq.
- assert(MarkG:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd3m en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya3 before bs pl rows n bo arr tx log builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y7b start sys target M(Yac _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yai _ _(proj1 nibble_key_checked)YD8 post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(YkG before done_ target rv(YJ _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yj last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(Yj before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept(n2w 88)(w2n bs+80-88)target);[change(memory(Yj en)target=memory st target);now rewrite Entry|left;unfold YbC;right;right;right;right;right;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End QaiT.
Module QIk.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Q9V QhV Qabu Qcq Qay QDn QbG.
Theorem YdZP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,YbC bs pl rows n log bo arr builder tx base bytes ->YC base bytes a -> (w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y7a entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(Yd6M u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a(or_introl Region)Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Theorem YdZQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run Low High.
eapply(YdZP s t bs pl rows n bo arr tx log builder ret a M G Buf Lo Floor Run(n2w 88)(w2n bs+80-88)).
- unfold YbC;right;right;right;right;right;auto.
- unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n a+8<=w2n buf);lia.
Qed.
End QIk.
Module QaiU.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qan Qgr Qag QbY Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import QbG Qcq QbL QsJ QsR Qy0 Q7d QhX QBo QaiS QaiT QIk Qcg.
Theorem YdZR input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGU sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya3 lookup bs pl rows n bo arr tx log builder/\Yd67 sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder.
destruct(YdZN input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd6E input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:Ya3 result bs pl rows n bo arr tx log builder)by(change(Ya3(Yj result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(Y0g start lookup next M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:Ya3 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd3P result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(Ym4 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YdZQ lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yj result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(YdZO input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End QaiU.
Module QaiV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QdV QaX QZ Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QjV Qdy.
Definition system_fields:=match YbSq with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YN6 system_fields.
Import QaJ QsD QCU QbH Qyf Qai Qac Qbx.
Theorem YdZS {F}(start last:state 64 F)msg ptr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhS last ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yl last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeW _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdH _ _ _ _ _ Steps)as Reach.
pose proof(Yay _ _ _ _ Reach)as Order.
pose proof(YLY start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbT2),(proj2 YbT2)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YbSg st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcRX ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End QaiV.
Module QaiW.
Import QaC QEI Qbs Qay QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbx Qgy Qg4 QbH QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qac Qhf Qan Qbx QbY QdW Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import QbG Qcq QbL QsJ QsR QR6 QLQ QQi QQ5 QDn Qcg QdV Qa9 QaiU QahV QaiV QdW QjY.
Theorem YdZT input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGU sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yl wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys YhS wrapper/\ evaluate(YhS,wrapper)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yal bs tx/\w2n YG<=w2n bs) /\Ya3 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Yc8 wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdZR input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ym4 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd6O lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:Ya3 ready bs pl rows n bo arr tx log builder)by(change(Ya3(Yj ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd6H YHt Yl5 YhS ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdH _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y3y sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6L start wrapper next M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(Ycxw input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YIS _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YIS _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
destruct(YdXe _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(Yctp sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdZS start wrapper msg target lower M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yj ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y7T ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(Ycy1 ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End QaiW.
Module QaiX.
Import QDm QaC Qbs Qbe QaH QcU Qay Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QfV QbV Qbv QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac Qhf Qan QaJ QaD QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import QbG Qcq QhJ QbL QsJ QsR Qnh QKv Q79 QAw QbV QqK Qbv QfV Qa9 QaiW QDm QwG Qyf.
Theorem YdZU input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGU sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists en mid frame msg te before returned out tx log builder target,Yl en msg 40=Word(n2w 30000000) /\Ya sys(strlit "target")target/\memory en target=memory sys target/\Yl en msg 104=Word target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yco en/\ evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\Yhv en msg te/\ (Yal bs tx/\w2n YG<=w2n bs) /\Ya3 en bs pl rows n bo arr tx log builder/\(exists fence first,Yc8 en bs pl rows n bo arr tx log builder msg fence first) /\Ygt en msg bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ before/\ Ya before(strlit "out")out/\Yj before=Yj returned/\ exists entry,reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry/\ reached Ybe entry Yco en/\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdZT input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(wrapper&last&msg&tx&log&builder&target&Target&OperandEq&To&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm).
pose proof(Yay _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yl wrapper msg 40=Word(n2w 30000000)).
{ refine(proj2(YbeI start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YLY start lower M(Yac _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YJC start wrapper msg lower M(Yac _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd25 input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:Yhv wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd6U input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
destruct Inputs as(actual&Lower&UpperT&Cell24&Cell32&Cell104&Cell136&ZeroTail).
rewrite To in Cell24;injection Cell24 as<-.
assert(Inputs:Ygt wrapper msg bs)by(exists target;auto 8).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YLE _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya3 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd6S entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:Yc8 en bs pl rows n bo arr tx log builder msg fence first)by(exact(YDs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:Ygt en msg bs)by(exact(Y2Z entry en msg bs h stop Inputs Prefix(YQO entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Room:w2n msg+176<=w2n h)by(exact(YQO entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap&o&f&Heap&_&_&BFit&TFit&_);unfold Yn in H0,Heap;rewrite H0 in Heap;injection Heap as<-.
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:Yl en msg 104=Word target).
{ unfold Yl;rewrite Keep;[exact Cell104|rewrite Yo;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[unfold Yl;rewrite Keep;[exact Paid|rewrite Yo;pose proof(w2n_lt h);lia]|];split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply YaT|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End QaiX.
