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
Module QtE.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QvU QG QaZ QkK Qam QdD Qcz Qdq Qbr Qaf Qii QeL Qa7 Qbi QaT Qsv Qc1 Qbv Qgo Qdx Qc4 Qcw Qai Qkr QjL Qeu Qan Qau QbT QaXH Qad QQ Qa4 QaV Qab Qbw QaM Qbj QbH Qaa.
Local Opaque guestAst.
 
Theorem YSy {F} mark site(start en:state 64 F)lower:
(forallb(cut_entry Yh2 mark Yvc)(functions guestAst)=true/\
Yfc Yh2 mark Yvc QG.entry_call=true/\
Yfc Yh2 mark Yvc site=false/\
forallb(YaG mark QcG.writer_family)(functions guestAst)=true/\
excludes_site mark QcG.writer_family YtE=true/\
forallb(YaG mark YOx)(functions guestAst)=true/\excludes_site mark YOx Yp7=true/\
mark Yas=false/\mark(Seq Yp7 Ysj)=false/\mark site=true) ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start site en ->lower<=clock en ->exists bo initial,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
reached QG.entry_call start Yas initial/\Yo initial bo/\reached Yas initial site en.
Proof.
intros(Closed&Root&Bad&Writers&Xa&T&Ex&NoInit&NoClear&Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_&_&_&Only&_&Checked&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q&s&K&At&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ Path);lia]. }
destruct A as(bo&fp&sp&Ps&Os).
exists bo,s;split;[|exact(conj At(conj(proj1 Ps)Path))].
destruct block_output_name_checked as(Gtable&Gtail&_).
change(reached(Seq YtE(Seq Yp7 Ysj))s site en)in Path.
change(mark(Seq YtE(Seq Yp7 Ysj))=false)in NoInit.
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(p&a&Edge&R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaU _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya2 _ _ _ _ R)as[(E&_)|(p&t&Edge2&Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaU _ _ T _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtE,_)=(None,_) |- _=>destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B&Pa&Oa&Space)end.
match goal with Run:evaluate(Yp7,_)=(None,_) |- _=>pose proof(Ycqv _ _ bo(Yfi _ _ _ _(proj1 Ms)Edge)B(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Run)as G end.
pose proof(Yfi _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
rewrite(proj2(Yal _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End QtE.
Module Qagj.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf QagX Qdx Qc4 QaD QeH.
Definition receipt_journal {F}(s:state 64 F)(out:word 64):=exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\w2n log+YJ<=w2n out.
End Qagj.
Module Qagk.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo QbT Qdq QL6 Qaa Qag.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst Ybf.
 
Import QtE QeH Qagj.
Import SourceSemantics.
Import QcE Qm2 QAR Qa7 Qbi.
Theorem YdXM input ctxt s0 k s bo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yas s ->Yo s bo ->exists bs,w2n bs+80<=w2n bo/\forall p u,reached Yas s p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Reach)as C.
destruct(YcTH input ctxt s0 k st D Reach)as(hp&Heap&Hi&bs&tab&Bs&Slot&Low&Gap&End&Rep).
assert(Floor:YjJ(Yky(w2n bs+80))st)by(exists hp;split;[exact Heap|lia]).
destruct(Yph Yh2 Yeo st s Yas(w2n bs+80)output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old&Ptr&Bound&_).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
exists bs;split;[exact Bound|intros p u Path].
exact(eq_trans(proj2(Yal _ _(proj1 Qm2.block_pointer_after_init)_ _ _ _ C(proj2 Qm2.block_pointer_after_init) (Yn _ _ _ _ _ _ Sub Path)))Bs).
Qed.
End Qagk.
Module QUk.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo QbT Qdq QL6 Qaa Qag.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst Ybf.
 
Import QtE QeH Qagj.
Import SourceSemantics.
Import QcE Qm2 QAR Qa7 Qbi Qagk QI3 QQx.
Theorem YdXN input ctxt s0 k s bo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yas s ->Yo s bo ->Y2p start bo.
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVA input ctxt s0 k st Yas s D Reach Sub)as(key&bs&Key&B&Low).
destruct(YdXM input ctxt s0 k s bo D M At H)as(bs' &Fit&Glob).
rewrite(Glob _ _(reached_root _ _))in B;injection B as<-.
intros other G;fold start in Key;rewrite Key in G;injection G as<-;lia.
Qed.
End QUk.
Module QUl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Example receipt_tail_slots:forallb(fun k=>keeps_local k Yjf&&nobind k Yjf)
[strlit "txs";strlit "rcs";strlit "ntx"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qafz.
Theorem YdXO input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->
(forall u w,reached QG.entry_call start YtQ u ->Ya u(strlit "ntx")w ->exists n,n<=2^32/\n2w n=w) ->reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start YtQ source/\reached QG.entry_call start Yjf rows/\lreach Yjf rows site caller/\
Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\
Y2p start tx/\Y2p start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yz/\Yo rows top.
Proof.
intros D start Sites Counts En Path Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
destruct(YdTn _ _ _ _ en caller _ _ receipt_binding_before_builders Path Here)as(u&At&To).
pose proof(Yn _ _ _ _ _ _ En At)as Pub.
destruct(Ycqx start u M B Sites Pub)as(bo&tx&w&rc& (init&Begin&BoHeap) &Tx&N&Bo&Dom&Slot&Gap&Fit&Hp&Cap).
pose proof(YdXN input ctxt s0 k init bo D M Begin BoHeap)as Scratch.
destruct(Counts u w Pub N)as(n&Bound& <-).
destruct(Yl0 _ _ _ _ _ _ _ _ To)as[(-> &_)|(body&ls&rt&val&z&Enter&Run&Sh&Rest)];
[destruct Here as[Bad _];discriminate Bad|].
pose proof Enter as(vs&Args&Look&Tick).
assert(Ret:rt=One)by exact(proj2(proj2(YdU9 u _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ Pub)Yew Look))).
assert(Edge:reached QG.entry_call start Yjf(set_var(strlit "rcs")val(set_locals(locals u)z)))by(eapply reached_child;[exact Pub|eapply continuation_run;[exact Enter|exact Run|exact Sh|rewrite Ret;exact Sh]]).
destruct(Ycql u vs Args)as(arg&A& ->).
unfold Ya in A;rewrite N in A;injection A as<-.
destruct(Yo3 u _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ Pub)Yew Enter Args)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdU st z(YGQ(n2w n))val(YP _ _(proj1 M)_ _ Pub)eq_refl Run)as(ptr&P0&Space&Limit& -> &Mem&G)end.
change(Yo u ptr)in P0;unfold Yo in Hp,P0;rewrite Hp in P0;injection P0 as<-.
specialize(Space Cap).
assert(Bytes:w2n(YGQ(n2w n))=16*n+16).
{ unfold YGQ,word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(n<=4294967296)in Bound;rewrite !N.mod_small by lia;lia. }
lazymatch type of Rest with lreach _ ?st _ _=>set(rows:=st)in*end.
assert(Local:forall key,In key[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)key=FLOOKUP(locals rows)key).
{ intros key In;apply(YiR key Yjf rows site caller);[|exact Rest].
exact(proj1(forallb_forall _ _)receipt_tail_slots key In). }
exists u,rows,tx,rc,n,(Yab rc(YGQ(n2w n)));split;[exact Pub|split;[exact Edge|split;[exact Rest|]]].
unfold Ya;rewrite !Local by(cbv;tauto);unfold rows;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Tx|split;[reflexivity|split;[exact N|]]];rewrite Bytes in Fit,Space.
split;[intros key K;specialize(Scratch key K);lia|split;[intros key K;specialize(Scratch key K);lia|]].
split;[exact Bound|split;[lia|split;[lia|split;[exact Limit|]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QUl.
Module Qagl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagJ QUl QQx QmO Qao QJ Qaf SiteTracker QG Qaj QQ Qch Qc8 Qai QU Qav Qak Qae QT QN Qay QY Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem YdXP input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start YtQ source/\reached QG.entry_call start Yjf rows/\lreach Yjf rows site caller/\
Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\
Y2p start tx/\Y2p start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\
w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yz/\Yo rows top.
Proof.
intros D start Sites En Path Here.
refine(YdXO input ctxt s0 k en site caller args D Sites _ En Path Here).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as[Pr Sv].
intros u w Pub N;destruct(YdVC start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdVE input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as<-.
exists n;auto.
Qed.
Theorem YdXQ input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start YtQ source/\lreach Yjf rows site caller/\
Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\
Y2p start tx/\Y2p start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\
w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yz/\Yo rows top.
Proof.
intros D start Sites En Path Here.
destruct(YdXP input ctxt s0 k en site caller args D Sites En Path Here)as(u&rows&tx&rc&n&top&Pub&_&Rest&All).
exists u,rows,tx,rc,n,top;exact(conj Pub(conj Rest All)).
Qed.
End Qagl.
Module QTd.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Definition YdXR(receipt:bool):=if receipt then strlit "rls" else strlit "logs".
Definition YdXS:list(exp 64):=[Const(n2w 8);Const(n2w 16)].
Definition YdXT receipt(p:prog 64):=match p with|DecCall k One f[Const w;Const n]_=>bool_decide(k=YdXR receipt) &&bool_decide(f=strlit "lst_new") &&bool_decide(w=n2w 8) &&bool_decide(n=n2w 16)
|_=>false end.
Definition YdXU(p:prog 64):=match p with DecCall _ _ _ _ q=>YC0 q|_=>false end.
Definition YdXV:=fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"alloc";"trap_with"]).
Example block_list_cuts:forall receipt,forallb(cut_entry(YdXT receipt)Y1N Yvc)(functions guestAst)=true/\
Yfc(YdXT receipt)Y1N Yvc QG.entry_call=true/\
Yfc(YdXT receipt)Y1N Yvc Ybf=false/\
forallb YdXU(YeY(YdXT receipt)QG.entry_call)=true/\
forallb(YaG Y1N YdXV)(functions guestAst)=true/\
forallb(YaG(YdXT receipt)Yl4)(functions guestAst)=true/\
forallb(YaG(YdXT receipt)Yjn)(functions guestAst)=true.
Proof. destruct receipt;vm_compute;repeat split;reflexivity. Qed.
Lemma YdXW receipt p:YdXT receipt p=true ->exists tail,p=DecCall(YdXR receipt)One(strlit "lst_new")YdXS tail.
Proof. destruct p;try discriminate;unfold YdXT;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as(((K&N) &W) &Cap).
apply bool_decide_spec in K,N,W,Cap;subst;eauto.
Qed.
Definition YdXX {F}(s:state 64 F):=set_locals((FEMPTY|+ (strlit "esz",ValWord(n2w 8))) |+ (strlit "cap",ValWord(n2w 16)))(dec_clock s).
Lemma YdXY {F}(s:state 64 F)b ls rt:code s=Yh ->QJ.entry_call s(strlit "lst_new")YdXS b ls rt ->b=Yi guestFn_lst_new/\set_locals ls(dec_clock s)=YdXX s.
Proof.
intros C(vs&A&L&_);injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;split;reflexivity|discriminate L].
Qed.
Local Opaque guestAst Yh YeY Ybf.
Theorem YdXZ {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybf en ->lower<=clock en ->exists tail s ret l data hp,reached QG.entry_call start(DecCall(YdXR receipt)One(strlit "lst_new")YdXS tail)s/\
evaluate(Yi guestFn_lst_new,YdXX s)=(Some(panSem.Return(ValWord l)),ret) /\
Yo s l/\
reached QG.entry_call start tail(set_var(YdXR receipt)(ValWord l)(set_locals(locals s)ret)) /\
Yfg ret l data 0 16/\ w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yz/\Yo en hp/\
reached tail(set_var(YdXR receipt)(ValWord l)(set_locals(locals s)ret))Ybf en.
Proof.
intros M Base Prior Saved Visit Time.
destruct(block_list_cuts receipt)as(Closed&Root&Bad&Tails&Ex&NoArena&NoInit).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(cmd&s&Mark&Seen&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)Seen Mark)as Member.
apply forallb_forall with(x:=cmd)in Tails;[|exact Member].
destruct(YdXW _ _ Mark)as(tail& ->).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
assert(A:Y8 s).
{ eapply(YkO(YdXT receipt)start s _ lower);try eassumption;try reflexivity;try solve[intros;reflexivity|destruct receipt;vm_compute;reflexivity|pose proof(YaE _ _ _ _ Path);lia]. }
destruct A as(l&fp&sp&Ptr&Ord).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&caller&Edge&Rest)];[discriminate E|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ Ex _ _ _ _ _ _ C H(eq_refl:YdXV(strlit "lst_new")=true))as No end.
pose proof(YaU _ _ Ex _ _ _ _(Yfi _ _ _ _ C Edge)No Rest)as X;destruct block_output_dominates_messages as(_&_&_&_&_&_&Yes);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdXY _ _ _ _ C H)as(Body&State);subst;rewrite State in*end.
match goal with Run:evaluate(Yi guestFn_lst_new,YdXX s)=(Some(panSem.Return ?rv),?ret) |- _=>destruct(YdL3(YdXX s)ret l rv C(proj1 Ptr)(proj1(proj2 Ord))Run)as(esz&cap&Esz&Cap&Next&Room& -> &Header&Words);change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap;injection Esz as<-;injection Cap as<-;set(data:=Yab l(n2w 24))in*;set(next:=Yab data(n2w 128))in*;change(Yo ret next)in Next;change(w2n data+128<=w2n next<=w2n Yz)in Room end.
lazymatch type of Rest with reached ?tail0 ?st _ _=>set(caller:=st)in*end.
assert(Floor:YjJ(Yky(w2n data+128))caller)by(exists next;exact(conj Next Room)).
destruct block_output_dominates_messages as(_&_&_&_&Writers&_&Yes).
destruct(Yph _ _ _ _ _ _ Writers(Yfi _ _ _ _ C Edge)Tails Floor Rest Yes)as(hp&Heap&Lo).
lazymatch type of Rest with reached ?tail0 _ _ _=>eexists tail0,s,_,l,data,hp end;split;[exact Seen|split;[eassumption|split;[exact(proj1 Ptr)|split;[eapply reached_child;eassumption|split;[exact Words|]]]]].
exact(conj(proj1 Header)(conj Lo(conj Heap Rest))).
Qed.
End QTd.
Module QJy.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc.
Definition YdXa(p:prog 64):=match p with DecCall k One f _ _=>bool_decide(k=strlit "rcs") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition YdXb:=Store(Yfs(strlit "bo")32)(Var Local(strlit "rcs")).
Definition Y2K:=match Yjf with Seq _ q=>q|_=>Skip end.
Example receipt_array_cuts:forallb(cut_entry YdXa Y1N Yvc)(functions guestAst)=true/\
Yfc YdXa Y1N Yvc QG.entry_call=true/\
Yfc YdXa Y1N Yvc Ybf=false/\
YeY YdXa QG.entry_call=[YtQ] /\
forallb(YaG YdXa Yl4)(functions guestAst)=true/\
forallb(YaG YdXa Yjn)(functions guestAst)=true/\
YC0 Yjf=true/\
Yjf=Seq YdXb Y2K.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QJy.
Module Qagm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qc1 QcG Qc4 QJy QmO Qax QG SiteTracker Qao QJ Qa4 Qae Qad QN.
Open Scope N_scope.
Local Definition YdXc(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaG YdXc writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdXd {F}(rows caller:state 64 F)site args top:code caller=Yh ->lreach Yjf rows site caller ->YN site(strlit "build_mpt_indexed")args ->Yo rows top ->w2n top<=w2n Yz ->exists mark,Yo caller mark/\w2n top<=w2n mark<=w2n Yz.
Proof.
intros C Path Here Hp Fit.
assert(P:=Yac _ _ _ _ Path).
assert(C0:code rows=Yh)by(rewrite<-(Ylt _ _ _ _ P);exact C).
assert(On:YdXc site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
refine(Yph YdXc Yjf rows caller site(w2n top)outside_writers C0
ltac:(pose proof receipt_array_cuts;tauto)_ P On).
exists top;split;[exact Hp|lia].
Qed.
End Qagm.
Module Qagn.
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
Import Qagl Qagm QQx QafJ QmO QPX QgL QeV Qae Qad Qaf Qao SiteTracker Qeq QU QG Qch QJ QT Qam QN Qaj QcX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma YdXe {A B}(f:A->option B)x y z a b vs:f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z);[intros _;eexists;reflexivity|discriminate]. Qed.
Definition YdXf {F}(start:state 64 F):=forall en site caller key root arr n mark,reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->YN site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->Yo caller mark ->w2n arr+16*n<=w2n mark ->YoF caller arr mark n.
Definition YdXg {F}(start:state 64 F):=forall en site caller args ls,reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yi guestFn_build_mpt_indexed)ls One ->Some args=List.nth_error Y1m 2 ->YdRq start(set_locals ls(dec_clock caller)).
Theorem YdXh input ctxt s0 k en site caller args ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdXf start ->reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yi guestFn_build_mpt_indexed)ls One ->
(Some args=List.nth_error Y1m 0 \/Some args=List.nth_error Y1m 1) ->YdRq start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values En Path Here Enter Which.
destruct(YdXQ input ctxt s0 k en site caller args D Sites En Path Here)as(source&rows&tx&rc&n&top&_&Tail&Tx&Rc&N&TxOrder&RcOrder&Bound&TxRoom&RcRoom&Fit&Hp).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code caller=Yh)by exact(Yc2 _ _ _ _(YP _ _ Cs _ _ En)Path).
destruct(YdXd rows caller site args top C Tail Here Hp Fit)as(mark&Mark&High&Cap).
assert(Build:forall key root arr,((key=strlit "txs" /\root=strlit "txroot" /\arr=tx) \/(key=strlit "rcs" /\root=strlit "rroot" /\arr=rc)) ->args=[Var Local key;Var Local(strlit "ntx");Var Local root] ->YdRq start(set_locals ls(dec_clock caller))).
{ intros key root arr Ch ->.
assert(Ar:Ya caller key arr)by(destruct Ch as[(-> & -> & ->)|(-> & -> & ->)];assumption).
assert(Order:Y2p start arr)by(destruct Ch as[(_&_& ->)|(_&_& ->)];assumption).
assert(Room:w2n arr+16*n<=w2n mark)by(destruct Ch as[(_&_& ->)|(_&_& ->)];lia).
assert(V:YoF caller arr mark n)by(eapply(Values en site caller key root arr n mark En Path);try eassumption;tauto).
pose proof Enter as(vs&Args&Lookup&Tick).
destruct(YdXe(eval caller) (Var Local key) (Var Local(strlit "ntx")) (Var Local root)_ _ _ Ar N Args)as(out&A).
destruct(Yo3 caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_& ->).
exists mark,arr,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y99;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]]. }
destruct Which as[Which|Which];injection Which as ->.
- apply(Build(strlit "txs")(strlit "txroot")tx);[left;auto|reflexivity].
- apply(Build(strlit "rcs")(strlit "rroot")rc);[right;auto|reflexivity].
Qed.
Theorem YdXi input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdXf start ->YdXg start ->YdSZ start.
Proof.
intros D start Sites Values Withdraw en site caller args ls En Path Here Enter Which.
destruct Which as[<-|[<-|[<-|[]]]].
- apply(YdXh input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);left;reflexivity.
- apply(YdXh input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);right;reflexivity.
- exact(Withdraw en site caller _ ls En Path Here Enter eq_refl).
Qed.
End Qagn.
Module Qago.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafq Qafs Qag0 QagF Qagn QbW QPX QQx QaP Qae Qaf QN QT QJ SiteTracker Qao Qad QU Qd0 Qeq QG Qch QQ Qav Qam Qaj Qan.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YdXj input ctxt s0 k block s site caller args hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdXf start ->reached QG.entry_call start YiU block ->lreach YiU block tx_root_allocation s ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y1m 2 ->Yo s hp ->w2n hp<=w2n Yz ->
(forall a,cells frame a ->w2n YG<=w2n a/\Y2p start a/\w2n a+8<=w2n hp) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites Values At Start Trail Here Which H0 Limit Cells Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YdTv block s caller site args hp frame C Start Trail Here Which H0 Limit Held)as(b&top&AtB&R&Hb&Before&Cap&Fb).
{ intros u z key x y dst mark actual Earlier L Out Hp Low Fit Bound F0 Run.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Call.
eapply(YdUB input ctxt s0 k u z x y(strlit key)dst mark frame D Sites Call).
- intros ls En;eapply(YdXh input ctxt s0 k block _ u _ ls D Sites Values At L);[split;reflexivity|exact En|exact Earlier].
- exact Out.
- exact Hp.
- pose proof(w2n_lt mark);lia.
- intros a Own;destruct(Cells a Own)as(Front&Key&Old);repeat first[assumption|split|left;lia|lia].
- exact F0.
- exact Run. }
eapply(YdUq start b caller site args top frame M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ At(Yac _ _ _ _ AtB))R Here Hb Cap);[|exact Fb].
intros a Own;destruct(Cells a Own)as(Front&_&Old);split;[exact Front|lia].
Qed.
End Qago.
Module Qagp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaem Qaep Qcl Qaf Qao QG SiteTracker QJ Qax QN QT Qd0.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:forallb(YqQ builder_shape builder_named)(functions guestAst)=true/\
forallb(YaG(YhY builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qeq Qaet QgL QeV Qae QcE QgD Qad QU QPX Qafq QbW.
Local Transparent Yh.
Local Opaque guestAst.
Theorem YdXk {F}(start s caller:state 64 F)site args:code start=Yh ->reached QG.entry_call start tx_root_allocation s ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y1m 2 ->exists block,reached QG.entry_call start YiU block/\lreach YiU block tx_root_allocation s.
Proof.
intros C Path Trail Here Which.
destruct(YNo _ _ _ _ Path)as[Local|(p&initial&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(YfF _ _ _ _ _ _(YdTt _ _ _ _ _ _ Local Trail)Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yh name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(YfF _ _ _ _ _ _(YdTt _ _ _ _ _ _ Local Trail)Here)as A.
pose proof Decl as DF;unfold Yh in DF.
pose proof(YdQY(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0060.QPX.lists_checked)in M.
destruct ProofBatch0060.QPX.declarations as(B&S);destruct ProofBatch0060.QPX.lists_checked as(_&BA&_).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yi guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;injection Which as ->;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=YiU)by(unfold YiU;congruence);subst pc;eauto.
Qed.
End Qagp.
Module Qagq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfj QaX5 QaO6 Qhk Qbi Qa7 Qf3 Qaa QJ Qaf Qao Qax QaT QG QfB QaO QcD Qah QT QN QU QcX Qbj Qqo QY QcV Qc9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaX QaZ1.
Import SourceSemantics.
Import QaX4 Qdl QcE Qan Qae Qad QeV QgD QgL QaX6 Qaj Qhf QaYm QaYk QZ QaYo QhQ QdD QafD Qch Qeq QbW.
Import Qafg QafC QaZ0 QfB QQ Qav Qam Qay QU QdS Qafk Qafo QQx SiteTracker.
Import extra.
Lemma YdXl input ctxt s0 k en si0 pl0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->w2n YG<=w2n(pl0+n2w 56)%w/\ Y2p start(pl0+n2w 56)%w.
Proof.
intros D start At Input Payload.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdSN start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdTN input ctxt s0 k h si pl D To Si Obj)as(Front&Gap&_&Keys).
assert(Cap64:w2n Yz+56<dimword 64)by(vm_compute;reflexivity).
unfold Y2p;rewrite Yq by lia;split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Theorem YdXm input ctxt s0 k block site caller args pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YiU block ->lreach YiU block site caller ->YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl ->w2n YG<=w2n(pl+n2w 56)%w/\Y2p start(pl+n2w 56)%w.
Proof.
intros D start Sites At Path Here Pl.
destruct(YdTZ input ctxt s0 k block site caller D Sites At(Yac _ _ _ _ Path))as(rows&arr&n&hdr&mark&_&_&_&_&_&_&_&_&_&_&_&en&si&p&Header&Si&Obj&_&_&InSi&InObj&_).
pose proof(YdTi block caller site args si p InSi InObj Path Here)as Pc.
unfold Ya in Pc;rewrite Pl in Pc;injection Pc as<-.
exact(YdXl input ctxt s0 k en si pl D Header Si Obj).
Qed.
Import QSI QaP QeV QfW.
Lemma YdXn {F}(start:state 64 F)pl arr mark n:w2n YG<=w2n(pl+n2w 56)%w ->Y2p start(pl+n2w 56)%w ->w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->forall a,cells(YdTj pl arr mark n)a ->w2n YG<=w2n a/\ Y2p start a/\w2n a+8<=w2n mark.
Proof.
intros Front Keys Gap Room a Cell.
assert(Order:w2n(pl+n2w 56)%w<=w2n a/\ w2n a+8<=w2n mark).
{ destruct Cell as[Eq|(j&J& [->| ->])].
- change(a=(pl+n2w 56)%w)in Eq;subst a;lia.
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
- unfold YpY;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia. }
split;[lia|split;[intros key K;specialize(Keys key K);lia|lia]].
Qed.
End Qagq.
Module QtI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq QmO Qb2 QTc QaN Qbp Qcf Qah SiteTracker Qeq Qd0 Qao QJ.
Open Scope N_scope.
Fixpoint first_mark_before_call(mark:prog 64->bool)name p:option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ q=>first_mark_before_call mark name q|DecCall _ _ f _ q=>if bool_decide(f=name)then None else first_mark_before_call mark name q|Seq a b=>match allcalls name a with[]=>first_mark_before_call mark name b|_=>None end|_=>None end.
Lemma Yyn {F} mark name p q(s u:state 64 F)target args:first_mark_before_call mark name p=Some q ->lreach p s target u ->YN target name args ->exists mid,caller_path mark q mid p s/\lreach q mid target u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[first_mark_before_call]in Check;lazymatch type of Check with context[if mark ?p then _ else _]=>destruct(mark p)eqn:On in Check end;try solve[injection Check as<-;exists entry;split;[apply at_mark;exact On|exact Path]];try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&t&Edge&Rest)];[contradiction|].
inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(allcalls name p1)eqn:No in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[contradiction| |].
+pose proof(YfF _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
+destruct(IHp2 _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(bool_decide _)eqn:N in Check;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)].
+destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
+inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
Lemma YCJ {F} mark q(t:state 64 F)p s:caller_path mark q t p s ->lreach p s q t.
Proof.
induction 1;[apply lr0| | |];eapply YdTt;[eapply lrs;[apply lr0|eapply l_dec;eassumption]|exact IHcaller_path|eapply lrs;[apply lr0|apply l_seqr;eassumption]|exact IHcaller_path|eapply lrs;[apply lr0|eapply l_cont;eassumption]|exact IHcaller_path].
Qed.
End QtI.
Module Qagr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qafq QmO Qb2 Qc1 QcG Qc4 Qeu Qax QJ Qae Qad QN QaS.
Open Scope N_scope.
Local Example txroot_outside_heap_writers:forallb(YaG(Yu0(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example beacon_tracks_floor:YC0 YaV=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdXo {F}(s t:state 64 F)low:code s=Yh ->YaJ low(globals s) ->reached YaV s tx_root_allocation t ->exists hp,Yo t hp/\low<=w2n hp<=w2n Yz.
Proof.
intros C Floor Path;exact(Yph(Yu0(strlit "txroot"))YaV s t tx_root_allocation low
txroot_outside_heap_writers C beacon_tracks_floor Floor Path eq_refl).
Qed.
End Qagr.
Module Qags.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam Qafo Qafp QQx QY Qak QcX QdS QaP.
Local Lemma YdXp {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists value,f y=Some value.
Proof. cbn[OPT_MMAP];destruct(f x), (f y)eqn:Y;try discriminate;eauto. Qed.
Theorem YdXq input ctxt s0 k block site caller args ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YiU block ->lreach YiU block site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y1m 2 ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yi guestFn_build_mpt_indexed)ls One ->
(forall t bo pl arr n mark,reached YiU block YaV t ->lreach YaV t site caller ->Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)YW3=Some(ValWord arr) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals t) ->w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(YdTj pl arr mark n)mark ->holds(YdTj pl arr mark n)(memory t) ->holds(YdTj pl arr mark n)(memory caller)) ->YdRq start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites At Path Here Which Enter Preserve.
destruct(YdTk input ctxt s0 k block site caller args D Sites At Path Here)as(t&bo&pl&arr&n&mark&Reach&Tail&Pl&Ptr&Bound&Fits&Room&Gap&Order&Bo&Floor&Below&Held).
destruct(Preserve t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held)as(_&CountWord&Values).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ct:code t=Yh)by exact(YP _ _ Cs _ _(Yn _ _ _ _ _ _ At Reach)).
pose proof(Yac _ _ _ _ Tail)as Rest.
assert(On:ProofBatch0060.Qafp.YdTl site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct ProofBatch0060.Qafp.frontier_checks as[Outside Flow].
destruct(Yph _ YaV t caller site(w2n bo+88)Outside Ct Flow Floor Rest On)as(top&Hp&High).
change(Some args=Some[Var Global YW3;Ykh(strlit "pl")56;Var Local(strlit "wroot")])in Which;injection Which as ->.
pose proof Enter as(vs&A&Look&Tick).
destruct(YdXp _ _ _ _ _ A)as(value&Read).
destruct(Yg4 _ _ _ Read)as(w& ->).
destruct(YKZ _ _ _ _ Read)as(x&X&W).
unfold Ya in X;rewrite Pl in X;injection X as<-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold Yj in W;rewrite CountWord in W;injection W as<-.
destruct(ProofBatch0060.Qafp.YdTm(eval caller) (Var Global YW3) (Ykh(strlit "pl")56) (Var Local(strlit "wroot"))_ _ _ Ptr Read A)as(out&Args).
destruct(Yo3 caller _ _ _ _ _ _ _ _ _(YP _ _ Ct _ _ Rest)builder_decl Enter Args)as(_& ->).
exists top,arr,n;split;[|split;[intros _;exact Order|lia]].
split;[exact Hp|split;[reflexivity|split;[reflexivity|split;[exact Bound|split;[lia|]]]]].
apply(Ycg1 caller caller arr mark mark top n Values Room ltac:(lia));auto.
Qed.
End Qags.
Module QRK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q9C Qew Qfw Qac QaP QlJ QN QJ QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YdXr(p:prog 64):=match p with Assign Global _ _=>true|_=>YOF p end.
Lemma YdXs {F} root(start:state 64 F)frame p:YdXr p=true ->YFD root start(fun s=>holds frame(memory s))p.
Proof.
destruct p;try solve[apply YcsU];try discriminate.
destruct v;[discriminate|];intros _ s t r R E Good Held;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]in E;[destruct(is_valid_value _ _ _ _)in E|];injection E as<- <-;exact Held.
Qed.
Fixpoint returning_memory_reader(depth:nat)f:bool:=if bool_decide(f=strlit "trap_with")then true else match depth with|O=>false|S d=>match FLOOKUP Yh f with|Some(_, (p,_))=>checked_frame_control YdXr(returning_memory_reader d)p|None=>false end end.
Lemma YdXt {F} root(start:state 64 F)frame depth:code start=Yh ->Yxj root start(fun s=>holds frame(memory s))(returning_memory_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_memory_reader]in Safe;destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YNe in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YPg _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yh f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YLL root start _ C YdXr(returning_memory_reader d)IH(YdXs root start frame)b Safe s t _ R Run Logic.I).
Qed.
End QRK.
Module Qagt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QRK Qew Qfw QaN QJ QN Qaf Qac QaP Qao QtI QmO Qb2 Qafq.
Open Scope N_scope.
Local Opaque evaluate Yh.
Fixpoint prefix_frame_check(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=if mark p then true else match p with|Dec _ _ _ q=>prefix_frame_check mark allow q|Seq a b=>checked_frame_control YdXr allow a&&prefix_frame_check mark allow b|DecCall _ _ f _ q=>allow f&&prefix_frame_check mark allow q|_=>false end.
Definition YdXu:=List.map strlit["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";
"decode_transaction";"process_transaction";"process_withdrawals";"process_general_purpose_requests";
"build_block_access_list_rlp";"compute_state_root"].
Definition YdXv f:=existsb(fun k=>bool_decide(f=k))YdXu.
End Qagt.
Module Qagu.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition YdXw(p:prog 64):=match p with|Seq(panLang.Call(Some(Some(Global,k),None))f[Const _])_=>bool_decide(k=strlit "ts" /\f=strlit "alloc")
|_=>false end.
Local Example fresh_tx_exclusions:forallb(YaG YdXw Yl4)(functions guestAst)=true/\
forallb(YaG YdXw Yjn)(functions guestAst)=true/\
forallb(YaG YdXw QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdXx input ctxt s0 k b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YaV b ->YaJ low(globals b) ->reached YaV b(Yi guestFn_state_fresh_tx)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yi guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YgD _ M Base(YgE _(proj1 M)Sites))as(Prior&Saved).
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct fresh_tx_exclusions as(A&I&W).
assert(Arenas:Y8 s).
{ refine(YkO YdXw start s(Yi guestFn_state_fresh_tx)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp&fp&sp&Ptr&O).
destruct(Yph YdXw YaV b s(Yi guestFn_state_fresh_tx)low W C
Qagr.beacon_tracks_floor Floor Site eq_refl)as(mark&Hp&Bound).
pose proof(proj1 Ptr)as H;change(Yo s hp)in H;unfold Yo in H;rewrite Hp in H;injection H as<-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(YbDL s t ret a(path_mapped _ _ _ _ M R)Run mark fp sp Ptr O ltac:(lia))as(next&_&_&_&Same);exact Same.
Qed.
End Qagu.
Module Qagv.
Import finite_map.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qagu QaN QmO Qafq.
Definition YdXy f:=YdXv f&&negb(bool_decide(f=strlit "state_fresh_tx")).
End Qagv.
Module QPl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QRK Qew Qfw QaN QJ QN Qaf Qac QaP Qao QtI QmO Qb2 Qafq.
Open Scope N_scope.
Local Opaque evaluate Yh.
Fixpoint contextual_prefix_check(special mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=if mark p then true else match p with|Dec _ _ _ q=>contextual_prefix_check special mark allow q|Seq a b=>checked_frame_control special allow a&&contextual_prefix_check special mark allow b|DecCall _ _ f _ q=>allow f&&contextual_prefix_check special mark allow q|_=>false end.
Theorem YdXz {F} root(start:state 64 F)frame special mark allow q u p s:code start=Yh ->(forall p,special p=true ->YFD root start(fun st=>holds frame(memory st))p) ->Yxj root start(fun st=>holds frame(memory st))allow ->caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->reached root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply reached_child;[exact At|apply dec_run;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply reached_child;[exact At|apply seq_right_run;assumption]|].
exact(YLL root start _ C special allow Calls Special
a Head s mid None(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply reached_child;[exact At|eapply continuation_run;eassumption].
+pose proof H0 as(vs&Args&Look&Tick);rewrite(YP _ _ C _ _ At)in Look.
assert(Body:reached root start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply bound_run;exact H0]).
exact(Calls f vs pc ls rt Allowed Look _ mid v Body H1 Held).
Qed.
Import Qagt Qagv Qmr.
Definition YdY0(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)
|_=>false end.
Lemma YdY1 p:YdY0 p=true ->p=Ys8.
Proof.
destruct p;try discriminate;destruct o as[[[x|][y|]]|];try discriminate.
destruct l as[|e[|t l]];try discriminate;destruct e;try discriminate.
cbn[YdY0];intros P;apply bool_decide_spec in P as[-> ->];reflexivity.
Qed.
Definition YdY2 p:=YdY0 p||YdXr p.
Definition YdY3 f:=YdXy f&&negb(bool_decide(f=strlit "track_ancestor_access")).
Definition YdY4 f:=YdY3 f||bool_decide(f=strlit "state_fresh_tx") ||returning_memory_reader 8 f.
Example contextual_prefix_checked:contextual_prefix_check YdY2(Yu0(strlit "txroot"))YdY4 YaV=true.
Proof. vm_compute;reflexivity. Qed.
End QPl.
Module Qagw.
Import QaRx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfj QaX5 QaO6 Qhk Qbi Qa7 Qf3 Qaa QJ Qaf Qao Qax QaT QG QfB QaO QcD Qah QT QN QU QcX Qbj Qqo QY QcV Qc9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaX QaZ1.
Import SourceSemantics.
Import QaX4 Qdl QcE Qan Qae Qad QeV QgD QgL QaX6 Qaj Qhf QaYm QaYk QZ QaYo QhQ QdD Qfj Qag QaZ0 QafC QafD QdS Qay Qav Qam Qafg Qeq QafX Qab QQ.
Import extra.
Lemma YdY5 input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->Ya h(strlit "si")si ->memory h si=Word pl ->exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs.
Proof.
intros D start Site Si Obj;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycpx input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycxw input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &Bs&Before).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
exists bs;split;[rewrite G;exact Bs|lia].
Qed.
Import Qaz.
Theorem YdY6 input ctxt s0 k en fin ret rows si0 pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->reached Yf6 en YLz rows ->FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0) ->exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n(pl0+n2w 56)%w+8<=w2n bs/\w2n bs+80<=w2n arr0/\w2n(YE bs)+64<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSN start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdY5 input ctxt s0 k h si pl D To Si Obj)as(bs&Block&RecordLow).
destruct(YdT0 true _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst&arr&R&W&Hd&Up&_).
rewrite Array in W;injection W as<-.
destruct Table as(bs1&tab&B&_&_&Gap&Fit&_);rewrite Block in B;injection B as<-.
destruct(YcyR input ctxt s0 k h D To)as(bs2&hp&Name&Heap&KeyEnd&_).
rewrite Block in Name;injection Name as<-.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists bs;split;[|rewrite Yq by(pose proof(w2n_lt bs);lia);lia].
rewrite(Yar _ _(proj1 Qfj.block_pointer_after_init)(Yf6,_) (proj1 Me)eq_refl _ _ Run);exact Block.
Qed.
End Qagw.
Module Qagx.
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
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import extra.
Import Qao Qcl Qax QbW QaXF QcP Qc5 QaB QMC QaX QmO QaXI QafQ QafZ QafU QafS QG Qch QgD QeV QcE QaS Qan Qae Qaf QfB Qf8 Qaa Qaj Qav QdS QaRx QafP Qmw QafE.
Import SourceSemantics.
Import QafY Qaff Qafg Qafh Qafi Qafj Qafo Qagw Qag Qfj QaN Qaz.
Theorem YdY7 input ctxt s0 k block site caller args pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YiU block ->lreach YiU block site caller ->YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl0 ->FLOOKUP(globals caller)YW3=Some(ValWord arr0) ->exists bs,FLOOKUP(globals block)(strlit "bs")=Some(ValWord bs) /\ w2n(pl0+n2w 56)%w+8<=w2n bs/\ w2n bs+80<=w2n arr0/\w2n(YE bs)+64<=w2n arr0.
Proof.
intros D start Sites At Path Here Local Published;pose proof(Yac _ _ _ _ Path)as Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdTW start block M At)as(before&A&Edge).
destruct(YdTQ start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(YdT4 input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&Num&Bound&Front&Room&Cap&Order&Table&Bs&Heap&Values&Payload).
assert(Ptr:FLOOKUP(globals caller)YW3=FLOOKUP(globals rows)YW3)by(exact(YdSq en rows caller h fin ret site(YP _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si&pl&initial&Si&Obj&Count&FrontCell&Fits&Digit&InitialFloor&FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(YdTM input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YdTO input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig&SiDigit&SiFront&SiFit&SiFloor&SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(YdTM input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in*;rewrite(YdTV _ resumed before(YP _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite<-SiCall;exact Si. }
pose proof(YdTR before block si(YP _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YdTi block caller site args si pl SiBlock PtrBlock Path Here)as L.
unfold Ya in L,Local;rewrite L in Local;injection Local as<-.
rewrite Ptr,Addr in Published;injection Published as<-.
destruct(YdY6 input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as(bs&Record&Before&After).
exists bs;split;[|exact(conj Before After)].
destruct(Yal _ _(proj1 Qfj.block_pointer_after_init)constructor_tail resumed _ before(YP _ _(proj1 M)_ _ Resume)eq_refl To)as(_&Const).
assert(Rec:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(rewrite Const;exact Record).
inversion Edge;subst;exact Rec.
Qed.
End Qagx.
Module Qagy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam Qafo Qafp QQx QY Qak QcX QdS QaP Qago Qagp Qagq QtI QaN QmO Qafq Qagr Qags Qagn QafJ.
Definition YdY8 {F}(start:state 64 F):=forall block t s site caller args bo pl arr n mark,reached QG.entry_call start YiU block ->lreach YiU block site caller ->reached YiU block YaV t ->caller_path(Yu0(strlit "txroot"))tx_root_allocation s YaV t ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y1m 2 ->Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)YW3=Some(ValWord arr) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals t) ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(YdTj pl arr mark n)mark ->holds(YdTj pl arr mark n)(memory t) ->holds(YdTj pl arr mark n)(memory s).
Theorem YdY9 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdXf start ->YdY8 start ->YdSZ start.
Proof.
intros D start Sites Values Prefix.
apply(YdXi input ctxt s0 k D Sites Values).
intros block site caller args ls At Path Here Enter Which.
apply(YdXq input ctxt s0 k block site caller args ls D Sites At Path Here Which Enter).
intros t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held.
destruct(Yyn(Yu0(strlit "txroot"))(strlit "build_mpt_indexed")YaV tx_root_allocation t caller site args eq_refl Tail Here)as(s&Cut&Rest).
pose proof(Yac _ _ _ _(YCJ _ _ _ _ _ Cut))as Step.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ At Reach)as AtT;pose proof(Yn _ _ _ _ _ _ AtT Step)as AtS.
destruct(YdXk start s caller site args Cs AtS Rest Here Which)as(owner&Owner&Local).
destruct(YdXo t s(w2n bo+88) (YP _ _ Cs _ _ AtT)Floor Step)as(hp&H&Low&Cap).
pose proof(Prefix block t s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held)as F0.
destruct(YdXm input ctxt s0 k block site caller args pl D Sites At Path Here Pl)as(Front&Key).
apply(YdXj input ctxt s0 k owner s site caller args hp(YdTj pl arr mark n)D Sites Values Owner Local Rest Here Which H Cap);[|exact F0].
intros a Cell;destruct(YdXn start pl arr mark n Front Key Fits Room a Cell)as(F&K&Old).
split;[exact F|split;[exact K|lia]].
Qed.
End Qagy.
Module Qagz.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB.
Import Qa7f Qa7g Qa7i Q7X Qa7j QaP Q6m QaXL QmS.
Theorem YdYA {F}(s t:state 64 F)tx hp fp sp a:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(YDz,s)=(None,t) ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YDz in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QrU.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBP _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YQ _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCE bound last _ _ _ _ Mb Pm O Tb Fit Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(YcrF bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
End Qagz.
Module Qah0.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB.
Import Qa7f Qa7g Qa7i Q7X Qa7j QaP Q6m QaXL QmS Qagz QaXO QaO.
Lemma YdYB {F}(s t:state 64 F)key(tag:word 64)body:evaluate(If(Cmp asm.Equal(Var Local key)(Const tag))body Skip,s)=(None,t) ->Ya s key tag \/t=s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)key)as[[[w]| |]|]eqn:K;try discriminate E.
destruct(classical_dec(w=tag))as[->|Diff];[left;exact K|right].
cbn[ValWord asm.word_cmp]in E;destruct(bool_decide(w=tag))eqn:Eq in E;[apply bool_decide_spec in Eq;contradiction|].
change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
Lemma YdYC {F}(s t:state 64 F)auth tx a hp fp sp:mapped s ->Ya s(strlit "tx")tx ->YaK s hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate((if auth:bool then YVX else YOu),s)=(None,t) ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,i<400 ->a<>(tx+n2w i)%w)by(intros;apply YcrE;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
destruct auth.
- destruct(YdYB s t(strlit "t")(n2w 4)YbBi Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YbCW s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(YdYB s t(strlit "t")(n2w 3)(match YOu with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YcrQ s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem YdYD {F}(s t:state 64 F)tx hp fp sp a rv:mapped s ->Ya s(strlit "tx")tx ->YaK s hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(Seq YDz after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaD YDz after_access s t rv eq_refl Run)as(u&Acc&Rest).
destruct(YdYA s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1&P1&O1&G1&E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YDz eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YQ _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaD YOu(Seq YVX YbBl)u t rv eq_refl Rest)as(v&Blob&R2).
destruct(YdYC u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2&P2&O2&G2&E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YOu eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YQ _ u v _ Blob Mu)as Mv.
destruct(YaD YVX YbBl v t rv eq_refl R2)as(z&Auth&Sign).
destruct(YdYC v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3&P3&O3&G3&E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YVX eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(YbC5 z t tx rv a ltac:(intros;apply YcrE;[pose proof(w2n_lt hp);lia|exact Low|lia]) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_&E4).
now rewrite E4,E3,E2,E1.
Qed.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QaXR Qah0 Qcf.
Import alignment.
Lemma YdYE {F} mark target(u s:state 64 F)p tx hp fp sp a:caller_path mark target u p s -> @YcrW F(before_mark mark p) ->mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx Al Fit Low;destruct(YfJ _ _ _ _ _ Path)as(z&Run&Same).
rewrite<-(f_equal fst Same:memory z=memory u);exact(proj2(Check _ _ _ _ _ _ M P O Tx Al Fit Run)a Low).
Qed.
Example decoder_before_alloc_check:YlJ no_reads(before_mark(Yfd "tx")YyW)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdYF {F}(s t:state 64 F)base frame scratch cell rv:mapped s ->YaK s base frame scratch ->Ybz base frame scratch ->w2n cell+8<=w2n base ->evaluate(YyW,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M Pin Oin Low E;assert(Arenas:Y8 s)by(exists base,frame,scratch;auto);destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(YgK _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(YrC _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(Ylt _ _ _ _ R1);apply M|rewrite(YbD _ _ _ _ R1);apply M]).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YzZ _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&CleanAlloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YQ _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgK _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(Ylt _ _ _ _ Rb);apply M|rewrite(YbD _ _ _ _ Rb);apply M]).
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD2 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yh YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBF(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2&CleanSlice&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YQ _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(YgK _ _ _ _ after_slices_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbD2 _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yab h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(Ylt _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
destruct(YaD YDz after_access pre last rv eq_refl End)as(post&Arm&Rest).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(YrC _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(YrC _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
 
destruct(Ybb _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yi guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct(YfJ _ _ _ _ _ Path1)as(zero&Run0&Same0).
pose proof(Yf7 _(@Yhb F)_ decoder_before_alloc_check _ _ _(proj1 M)Run0)as SameStart.
pose proof(eq_trans(eq_sym Same0)SameStart)as PreAlloc.
assert(Base:tx=base)by(pose proof(proj1 P)as H;rewrite(f_equal snd PreAlloc:globals a=globals s)in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;pose proof(proj1 Pin)as J;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in J;rewrite J in H;injection H;auto).
assert(LowTx:w2n cell+8<=w2n tx)by(now rewrite Base).
assert(Al:aligned 3 tx)by(unfold Ybz in O;tauto).
assert(Bound:w2n tx+400<=w2n h)by(change(w2n(n2w 400:word 64))with 400 in Room;rewrite Hh;exact Room).
assert(T2:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
change(w2n(n2w 400:word 64))with 400 in Room.
pose proof(YdYE _ _ _ _ _ _ _ _ _ cell Path2(@YcrZ F)M1 P1 O1 T1 Al Room LowTx)as Header.
pose proof(YdYE _ _ _ _ _ _ _ _ _ cell Path3(@Ycrg F)M2 P2 O2 T2 Al ltac:(eapply N.le_trans;[exact Bound|];eapply N.le_trans;[|exact SliceRoom];lia)LowTx)as Fields.
pose proof(YdYD _ _ _ _ _ _ cell _ Mp Tp P3 O3 Before LowTx End)as Suffix.
rewrite(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last),Suffix,Fields.
change(memory mid cell=memory s cell).
rewrite(proj2(proj2 CleanSlice)cell ltac:(lia));change(memory b cell=memory s cell);rewrite Header.
change(memory allocated cell=memory s cell);rewrite CleanAlloc;exact(f_equal(fun g=>fst g cell)PreAlloc).
Qed.
Theorem YdYG {F}(s t:state 64 F)hp fp sp a rv:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n a+8<=w2n hp ->evaluate(Ynh,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M P O Low Run.
destruct(YbD3 s t rv M Run)as(en&last&Body&Me&Enter&Exit).
assert(Pe:YaK en hp fp sp)by(unfold YaK;rewrite(f_equal snd Enter:globals en=globals s);exact P).
rewrite(f_equal fst Exit:memory t=memory last),(YdYF en last hp fp sp a rv Me Pe O Low Body).
exact(f_equal(fun g=>fst g a)Enter).
Qed.
End Qah1.
Module Qah2.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qah1 Qmw.
Local Definition YdYH(p:prog 64):=match p with|Dec tx _(Const _) (Dec rc _(Const _)_)=>bool_decide(tx=strlit "tx" /\rc=strlit "rc")
|_=>false end.
Local Example tx_decode_exclusions:forallb(YaG YdYH Yl4)(functions guestAst)=true/\
forallb(YaG YdYH Yjn)(functions guestAst)=true/\
forallb(YaG YdYH QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdYI input ctxt s0 k root b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC0 root=true ->YgJ start ->reached QG.entry_call start root b ->YaJ low(globals b) ->reached root b(Yi guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yi guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Tracks Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YgD _ M Base(YgE _(proj1 M)Sites))as(Prior&Saved).
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct tx_decode_exclusions as(A&I&W).
assert(Arenas:Y8 s).
{ refine(YkO YdYH start s(Yi guestFn_decode_transaction)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp&fp&sp&Ptr&O).
destruct(Yph YdYH root b s(Yi guestFn_decode_transaction)low W C
Tracks Floor Site eq_refl)as(mark&Hp&Bound).
pose proof(proj1 Ptr)as H;change(Yo s hp)in H;unfold Yo in H;rewrite Hp in H;injection H as<-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
exact(YdYG s t mark fp sp a ret(path_mapped _ _ _ _ M R)Ptr O ltac:(lia)Run).
Qed.
Theorem YdYJ input ctxt s0 k b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YaV b ->YaJ low(globals b) ->reached YaV b(Yi guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yi guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start;exact(YdYI input ctxt s0 k YaV b s t low frame ret D Qagr.beacon_tracks_floor).
Qed.
End Qah2.
Module Q7H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam Qafo Qafp QQx QY Qak QcX QdS QaP Qago Qagp Qagq QtI QaN QmO Qafq Qagr Qags Qagn QafJ QPl Qagx Qagy Qag Qfj Qew Qah2.
Definition YdYK f:=YdY3 f&&negb(bool_decide(f=strlit "decode_transaction")).
End Q7H.
Module QSX.
Import QaE Qat.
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
Import QbW Qbf QdP Qdf QU Qa1 QN QT Qad Qc5.
Open Scope N_scope.
Import QWS QDX QJ QeV.
Definition YNV {F}(s:state 64 F)tx rc mark i:=YoF s tx mark i/\YoF s rc mark i.
End QSX.
Module Qah3.
Import QbJ Qaf Qc5.
Import extra.
Import Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QaX.
Import QaXK QOc QaXT QaXS Q7X QmS QrU ProtectedGlobal Qa2 QaO QQ.
Import QaC QbW Qat QaE Qaa Qafz QhW QQx.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End Qah3.
Module Qah4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import Qge QdS QoM QcG Qdx Qi3 Qgm QbW Qah3 QSX.
Theorem YdYL {F}(s t:state 64 F)low:let p:=QbW.YdB in
code s=Yh ->YaJ low(globals s) ->evaluate(p,s)=(None,t) ->YaJ low(globals t).
Proof.
intros p C Init E.
assert(Marks:YjY[]p=true)by reflexivity.
assert(Pure:Yhm p=true)by reflexivity.
assert(No:excludes_site Yl1 Ymb p=true)by reflexivity.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdO p s low 0).
{ apply(YbdR p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdK p s lower(Yky low)C(Y0d p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdH p s 0(Yky low)C(Y0d p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Lemma YdYM {F}(s t:state 64 F)ds js low:block_transactions s t ds js ->code s=Yh ->YaJ low(globals s) ->YaJ low(globals t).
Proof.
intros Trace;induction Trace;intros C Floor;[exact Floor|].
apply IHTrace;[change(code u=Yh);rewrite(evaluate_code_invariant _ _ _ _ H0);exact C|].
exact(YdYL(dec_clock s)u low C Floor H0).
Qed.
End Qah4.
Module Qah5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw Qc8 Qch Qam Qml Qae QbT QmO QbW QaXH Qab QaX Qbw QDX QaG QaL QU Qak Qa2 QY Qc5 Qhi QMC.
Theorem YdYN {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YtQ u ->lower<=clock u ->exists bo array n top,Ya u(strlit "ntx")n/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w/\Yj u bo 24=panSem.Word array/\
w2n bo+88<=w2n array/\w2n array+w2n(YGQ n)<=w2n top/\Yo u top/\w2n top<=w2n Yz/\array=Yab bo(n2w 88).
Proof.
intros M B Stand Pair Site Time.
destruct(YeG _ _ _ _ start u block_array_path(proj1 M)Site)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&q3&c& [= <-] &Ec&q4&d& [= <-] &Ed&_& <-).
assert(PriorTime:lower<=clock s).
{ pose proof(YAr _ _ _ _ Ea)as A;pose proof(YAr _ _ _ _ Eb)as B1;pose proof(YAr _ _ _ _ Ec)as C1;pose proof(YAr _ _ _ _ Ed)as D1;lia. }
assert(Arenas:Y8 s).
{ refine(YkO Yh2 start s Yas lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin PriorTime).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O);pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtE,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yp7,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Gap).
assert(G:globals b=globals a)by(apply(Ycqv a b bo(proj1(YQ _ _ _ _ Alloc Ms))Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(Yab bo(n2w 88)));lia|exact Clear]).
set(array:=Yab bo(n2w 88))in*.
assert(Pb:YaK b array fp sp)by(unfold YaK;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Clear(YQ _ _ _ _ Alloc Ms))).
destruct(Yma[seq_second]Ycqw _ _ _ _ _ YtQ b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Run& ->).
destruct(Ycql b vs Args)as(n&Ntx& ->);set(top:=Yab array(YGQ n)).
rewrite(proj1 Mb)in L;destruct(YzZ _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> &Space&Pm&Om&Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qa2.Ybx(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in*.
assert(Wrote:evaluate(Ycqj,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbK bound d _(loc "txs")_ array(YdC bound _ _ 24 Gb)V Wrote)as(D&Value&_).
destruct(Ybl _ _ _ _ Wrote)as(Ld&Gd).
exists bo,array,n,top;split;[unfold Ya;rewrite Ld;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold Yo;rewrite Gd;exact(proj1 Pm)|split;[exact(proj1(proj2 Om))|reflexivity]]]]]]].
Qed.
End Qah5.
Module Qah6.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QY QZ Qag QaL QaG Qak Qbc.
Definition YdYO(receipt:bool):N:=if receipt then 72 else 40.
Definition YdYP receipt:=Store(Yfs(strlit "bo")(YdYO receipt))(Var Local(YdXR receipt)).
Definition YdYQ(p:prog 64):=match p with DecCall _ _ _ _(Seq w _) =>Some w|_=>None end.
Example vector_publication_syntax:forall receipt,map YdYQ(YeY(YdXT receipt)QG.entry_call)=[Some(YdYP receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Example vector_observer_checked:forall receipt tail,let mark:=YdXT receipt in
let site:=DecCall(YdXR receipt)One(strlit "lst_new")YdXS tail in
forallb(cut_entry Yh2 mark Yvc)(functions guestAst)=true/\
Yfc Yh2 mark Yvc QG.entry_call=true/\
Yfc Yh2 mark Yvc site=false/\
forallb(YaG mark QcG.writer_family)(functions guestAst)=true/\
excludes_site mark QcG.writer_family YtE=true/\
forallb(YaG mark YOx)(functions guestAst)=true/\excludes_site mark YOx Yp7=true/\
mark Yas=false/\mark(Seq Yp7 Ysj)=false/\mark site=true.
Proof. intros[]tail;vm_compute;repeat split;reflexivity. Qed.
Definition YdYR(p:prog 64):=match p with DecCall _ _ _ _(Seq _ q)=>Some q|_=>None end.
Definition YdYS receipt:=match YeY(YdXT receipt)QG.entry_call with|p::_=>match YdYR p with Some q=>q|None=>Skip end|_=>Skip end.
Example vector_return_unique:forall receipt,map YdYR(YeY(YdXT receipt)QG.entry_call)=[Some(YdYS receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Local Opaque YdYS guestAst Yh Ybf YeY.
Import QaS.
Theorem YdYT {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybf en ->lower<=clock en ->exists rest t bo l data hp,rest=YdYS receipt/\
reached QG.entry_call start rest t/\reached rest t Ybf en/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n data+128)(globals t) /\
Yj t bo(YdYO receipt)=panSem.Word l/\Yfg t l data 0 16/\
w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yz/\Yo en hp/\data=Yab l(n2w 24).
Proof.
intros M Base Prior Saved Visit Time.
destruct(YdXZ receipt start en lower M Base Prior Saved Visit Time)as(tail&s&ret&l&data&hp&Seen&Run&Ptr&Root&Words&Header&Room&Heap&Path).
set(caller:=set_var(YdXR receipt)(ValWord l)(set_locals(locals s)ret))in*.
assert(Ts:lower<=clock s).
{ pose proof(YaE _ _ _ _ Path)as P;change(clock en<=clock ret)in P;pose proof(evaluate_clock _ _ _ _ Run)as R;change(clock ret<=clock s-1)in R;lia. }
destruct(YdKD _ _ start s lower(vector_observer_checked receipt tail)M Base Prior Saved Seen Ts)as(bo&h&Bo&H&Old).
unfold Yo in Ptr;rewrite Ptr in H;injection H as<-.
assert(C:=YP _ _(proj1 M)_ _ Seen).
assert(Bc:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo));rewrite(Yar _ _(proj1 block_output_name_checked) (Yi guestFn_lst_new,YdXX s)C eq_refl _ _ Run);exact Bo. }
assert(Mark:YdXT receipt(DecCall(YdXR receipt)One(strlit "lst_new")YdXS tail)=true)by(destruct receipt;reflexivity).
pose proof(Yc4 _ _ _ _ _(proj1 M)Seen Mark)as Member.
pose proof(in_map YdYR _ _ Member)as Which;rewrite vector_return_unique in Which.
apply(in_map YdYQ)in Member;rewrite vector_publication_syntax in Member.
destruct Member as[Eq|[]];destruct tail;try discriminate Eq;cbn[YdYQ]in Eq;injection Eq as<-.
pose proof(YP _ _(proj1 M)_ _ Root)as Cc.
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Last)];[discriminate E|];inversion Edge;subst.
- destruct block_output_dominates_messages as(_&_&_&_&Writers&_&Yes).
assert(No:excludes_site Y1N QcG.writer_family(YdYP receipt)=true)by(destruct receipt;reflexivity).
pose proof(YaU _ _ Writers _ _ _ _ Cc No Last);congruence.
- destruct(YbK caller t(Yfs(strlit "bo")(YdYO receipt))(Var Local(YdXR receipt))_ l(YdC _ _ _ _ Bc)(YaS _ _ _)H4)as(_&Cell&Keep).
assert(Canonical:data=Yab l(n2w 24)).
{ destruct(YdL4(YdXX s)ret l(ValWord l)C Ptr(proj2 Old)Run)as(cap&_&_&_&W&_).
destruct Words as(W0&_);rewrite W0 in W;now injection W. }
exists q,t,bo,l,data,hp.
split;[destruct Which as[Eq|[]];injection Eq;auto|].
split;[eapply reached_child;eassumption|split;[exact Last|]].
pose proof(proj2(Ybl _ _ _ _ H4))as G.
split;[rewrite G;exact Bc|].
assert(Fund:YaJ(w2n data+128)(globals ret)).
{ destruct(YdL3(YdXX s)ret l(ValWord l)C Ptr(proj2 Old)Run)as(esz&cap&Esz&Cap&Next&Space&_&_&W&_).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as<-;injection Cap as<-.
destruct Words as(W0&_);rewrite W0 in W;injection W as ->.
eexists;split;[exact Next|exact Space]. }
split;[rewrite G;exact Fund|split;[exact Cell|]].
split;[|tauto].
assert(Off:YdYO receipt<=72)by(destruct receipt;cbn;lia).
change(w2n data+128<=w2n hp<=2952790016)in Room.
destruct Words as(W0&W8&W16);unfold Yfg,Yj in*.
repeat split;rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite !Yq in Clash by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qah6.
Module Qah7.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc QJy QaXz QaS QaP Qaa QaB Qdd QZ QaL.
Local Opaque guestAst Yh Ybf.
Definition YdYU:=Yauk "bal_init" Ysj.
Definition YdYV {F}(s:state 64 F)bo arr:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals s) /\
Yj s bo 32=panSem.Word arr.
Definition YdYW p:=forall F(s en:state 64 F)bo arr,mapped s ->YdYV s bo arr ->reached p s Ybf en ->exists t,reached p s YdYU t/\reached YdYU t Ybf en/\YdYV t bo arr.
Lemma YdYX:YdYW YdYU.
Proof. intros F s en bo arr M L R;exists s;split;[constructor|auto]. Qed.
Lemma YdYY off e q:32<off<88 ->YdYW q ->YdYW(Seq(Store(Yfs(strlit "bo")off)e)q).
Proof.
intros O Next F s en bo arr M(Bo&Floor&Cell)Path.
destruct block_output_dominates_messages as(_&_&_&_&Ex&_&Yes).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(p&u&Edge&Tail)];[rewrite<-E in Yes;discriminate Yes|];inversion Edge;subst.
- pose proof(YaU _ _ Ex _ _ _ _(proj1 M)
(eq_refl:excludes_site Y1N QcG.writer_family(Store(Yfs(strlit "bo")off)e)=true)Tail);congruence.
- lazymatch goal with W:evaluate(Store _ _,_)=(None,_)|-_=>pose proof(proj2(Ybl _ _ _ _ W))as G;pose proof(Yr6 s u(Yfs(strlit "bo")off)e _(w2n bo+off)M(YdC s _ _ _ Bo))as Keep;pose proof(YQ _ _ _ _ W M)as Mu end.
assert(Space:w2n bo+88<dimword 64)by(destruct Floor as(h&H&Bounds);pose proof(w2n_lt h);lia).
assert(Ready:YdYV u bo arr).
{ split;[now rewrite G|split;[now rewrite G|]]. unfold Yj in*.
rewrite Keep;try assumption;rewrite Yq by lia;lia. }
destruct(Next F u en bo arr Mu Ready Tail)as(t&A&Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact A]|exact Rest].
Qed.
Lemma YdYZ k key sh args q:YdXV(YOw k)=true ->YdYW q ->YdYW(DecCall key sh(YOw k)args q).
Proof.
intros A Next F s en bo arr M(Bo&Floor&Cell)Path.
destruct(block_list_cuts false)as(_&_&_&_&Ex&_).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Yes).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(p&u&Edge&Tail)];[rewrite<-E in Yes;discriminate Yes|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ Ex _ _ _ _ _ _(proj1 M)H A)as No end.
pose proof(YaU _ _ Ex _ _ _ _(Yfi _ _ _ _(proj1 M)Edge)No Tail);congruence.
- set(frame:=YiE(bo+n2w 32)%w(panSem.Word arr)).
assert(Owned:forall a,cells frame a ->w2n a+8<=w2n bo+88).
{ intros a ->;rewrite Yq;[lia|destruct Floor as(h&_&Space);pose proof(w2n_lt h);lia]. }
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st)=(Some(panSem.Return _),_)|-_=>destruct(Ycuu k _ _ _ _ _ _ _ _ frame M H Floor Owned Cell W)as(Floor' &Cell');pose proof(YQ _ _ _ _ W M)as Mu;pose proof(YAn _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)H ltac:(destruct k;reflexivity))as Allowed;pose proof(Yar _ _(proj1 block_output_name_checked) (pr,st) (proj1 M)Allowed _ _ W)as G end.
lazymatch type of Tail with reached _ ?caller _ _=>assert(Ready:YdYV caller bo arr)by(split;[cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Cell')]);destruct(Next F caller en bo arr Mu Ready Tail)as(t&At&Rest)end.
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|exact Rest].
Qed.
Theorem YdYa:YdYW Y2K.
Proof.
repeat first[apply YdYX|apply YdYY;[cbn;lia|]|apply(YdYZ BlockAllocate);[reflexivity|]|apply(YdYZ BlockList);[reflexivity|]].
Qed.
Import Qah6.
Definition YdYb:=match Y2K with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YdYc {F}(start t en:state 64 F)lower bo arr:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Y2K t ->reached Y2K t Ybf en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->Yj t bo 32=panSem.Word arr ->exists ready,reached QG.entry_call start YdYU ready/\reached YdYU ready Ybf en/\
YdYV ready bo arr.
Proof.
intros M B Prior Saved Root Path Time Bo Cell.
destruct(YdKD _ _ start t lower(vector_observer_checked false YdYb)M B Prior Saved Root ltac:(pose proof(YaE _ _ _ _ Path);lia))as(b&hp&Name&Heap&Room).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mt)
(eq_refl:keeps_key(strlit "bo")Yny Y2K=true)Path))as Same.
rewrite Same,Name in Bo;injection Bo as<-.
assert(Ready:YdYV t b arr)by(split;[exact Name|split;[exists hp;auto|exact Cell]]).
destruct(YdYa F t en b arr Mt Ready Path)as(z&At&Rest).
exists z;split;[eapply Yn;eassumption|exact Rest].
Qed.
End Qah7.
Module Qqt.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc QJy QaXz QaS QaP Qaa QaB Qdd QZ QaL.
Local Opaque guestAst Yh Ybf.
Import Qah7 Qdm Qah Qay QaC Qlk.
Definition YkM:=Yauk "process_unchecked_system_transaction" YdYU.
Definition YdYd:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Definition builder_family f:=existsb(fun k=>bool_decide(f=k))(map strlit["bal_init";"htab_new";"alloc";"memzero";"trap_with"]).
Example receipt_builder_checks:YdYU=Seq YdYd(Seq Skip YkM) /\
forallb(YaG Y1N builder_family)(functions guestAst)=true/\
excludes_site Y1N builder_family YdYd=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Y90 {F}(s:state 64 F)bo low frame:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaJ low(globals s) /\holds frame(memory s).
Lemma YdYe {F} k key args(s t:state 64 F)bo low frame:
(forall x,cells frame x ->w2n x+8<=low) ->key<>strlit "bo" ->key<>strlit "heap_ptr" ->mapped s ->Y90 s bo low frame ->evaluate(panLang.Call(Some(Some(Global,key),None))(YOw k)args,s)=(None,t) ->Y90 t bo low frame.
Proof.
intros Owned Nb Nh M(Bo&Floor&Cell)Exec;rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate Exec].
destruct(lookup_code(code s)(YOw k)vs)as[[pc[ls rt]]|]eqn:L;[|discriminate Exec].
destruct(clock s=?0)eqn:Tick;[discriminate Exec|];rewrite fix_clock_evaluate in Exec.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Run;[destruct r|];try discriminate Exec.
destruct(negb _)in Exec;[discriminate Exec|];destruct(is_valid_value _ _ _ _)in Exec;[|discriminate Exec].
injection Exec as<-.
assert(C:QJ.entry_call s(YOw k)args pc ls rt)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(Ycuu k s mid args pc ls rt _ _ frame M C Floor Owned Cell Run)as((hp&Heap&Room) &Kept).
pose proof(YAn _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)C ltac:(destruct k;reflexivity))as Ok.
pose proof(Yar _ _(proj1 block_output_name_checked) (pc,set_locals ls(dec_clock s)) (proj1 M)Ok _ _ Run)as G.
split;[|split;[exists hp;split;[|exact Room]|exact Kept]];cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[congruence|rewrite G;exact Bo|congruence|exact Heap].
Qed.
Definition YdYf(p:prog 64):=forall F(s t:state 64 F)bo low frame ret,
(forall x,cells frame x ->w2n x+8<=low) ->mapped s ->Y90 s bo low frame ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Y90 t bo low frame.
Lemma YdYg k key args q:key<>strlit "bo" ->key<>strlit "heap_ptr" ->YdYf q ->YdYf(Seq(panLang.Call(Some(Some(Global,key),None))(YOw k)args)q).
Proof.
intros Nb Nh More F s t bo low frame ret Owned M L R;destruct(YaD(panLang.Call(Some(Some(Global,key),None))(YOw k)args)q s t ret eq_refl R)as(u&W&Tail).
exact(More F u t bo low frame ret Owned(YQ _ _ _ _ W M)(YdYe k key args s u bo low frame Owned Nb Nh M L W)Tail).
Qed.
Lemma YdYh:YdYf(Seq(Assign Global(strlit "bal_index")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros F s t bo low frame ret Owned M(B& (hp&H&Room) &W)E.
destruct(YaD(Assign Global(strlit "bal_index")(Const(n2w 0)))_ s t ret eq_refl E)as(u&Put&R).
rewrite evaluate_eqn in Put;cbn[evaluate_body eval]in Put;destruct(is_valid_value _ _ _ _)in Put;[injection Put as<-|discriminate Put].
rewrite evaluate_eqn in R;injection R as _<-.
split;[|split;[exists hp;split;[|exact Room]|exact W]].
all:cbn[set_kvar set_global set_globals globals set_locals];try rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem YdYi:YdYf(Yi guestFn_bal_init).
Proof.
repeat first[apply YdYh|apply(YdYg BlockHashTable);[discriminate|discriminate|]|apply(YdYg BlockAllocate);[discriminate|discriminate|]].
Qed.
Theorem YdYj {F}(start z en:state 64 F)bo low frame:
(forall a,cells frame a ->w2n a+8<=low) ->mapped start ->reached QG.entry_call start YdYU z ->reached YdYU z Ybf en ->Y90 z bo low frame ->exists t,reached QG.entry_call start YkM t/\reached YkM t Ybf en/\
Y90 t bo low frame.
Proof.
intros Owned M Root Path Ready;destruct receipt_builder_checks as(Syntax&Ex&No).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Mark).
pose proof(path_mapped _ _ _ _ M Root)as Mz.
rewrite Syntax in Root,Path.
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
{ pose proof(YaU _ _ Ex _ _ _ _(proj1 Mz)No Tail);congruence. }
match goal with W:evaluate(YdYd,_)=(None,?st) |- _=>pose proof(YQ _ _ _ _ W Mz)as Mt;assert(Rt:Y90 st bo low frame)end.
{ match goal with W:evaluate(YdYd,_)=(None,_)|-_=>destruct(YbE _ _ _ _ _ W Logic.I)as(vs&pc&ls&rt&rv&mid&_&L&Run&_& ->)end.
assert(Fn:FLOOKUP Yh(strlit "bal_init")=Some([],(Yi guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mz),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdYi F(set_locals ls(dec_clock z))mid bo low frame rv Owned Mz Ready Run). }
assert(RootT:reached QG.entry_call start(Seq Skip YkM)t)by(eapply reached_child;[exact Root|exact Edge]).
destruct(Ya2 _ _ _ _ Tail)as[(E&_)|(q&u&Step&Last)].
{ pose proof(f_equal Y1N E)as Bad;change(false=true)in Bad;discriminate Bad. }
inversion Step;subst.
{ pose proof(YaU _ _ Ex _ _ _ _(proj1 Mt)(eq_refl:excludes_site Y1N builder_family Skip=true)Last);congruence. }
match goal with W:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in W;injection W as<- end.
exists t;split;[eapply reached_child;[exact RootT|exact Step]|auto].
Qed.
Theorem YdYk {F}(start z en:state 64 F)bo arr:mapped start ->reached QG.entry_call start YdYU z ->reached YdYU z Ybf en ->YdYV z bo arr ->exists t,reached QG.entry_call start YkM t/\reached YkM t Ybf en/\
YdYV t bo arr.
Proof.
intros M R Path Ready;apply(YdYj start z en bo(w2n bo+88)(YiE(bo+n2w 32)%w(panSem.Word arr)));try assumption.
intros x ->;destruct Ready as(_& (h&_&S) &_);rewrite Yq;pose proof(w2n_lt h);lia.
Qed.
End Qqt.
Module QIW.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC.
Section UniqueSite.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Definition YdYl(p:prog 64):bool:=match p with|Seq a b|If _ a b=>off a&&off b|While _ _=>false|Dec _ _ _ b=>off b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f&&off b|Call _ f _=>outside f|_=>true end.
Definition YdYm(p:prog 64):bool:=match p with|Seq a b=>off a||off b|While _ b=>off p|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f||off b|_=>true end.
Definition separated(p:prog 64):bool:=if mark p then YdYl p else YdYm p.
Hypothesis closed:forallb(YaG mark outside)(functions guestAst)=true.
Local Opaque guestAst Yh evaluate.
Lemma YdYn {F} p(s:state 64 F)q t:code s=Yh ->YdYl p=true ->child_run p s q t ->off q=true.
Proof.
intros C Q H;destruct H;cbn[YdYl]in Q.
- exact Q.
- exact(proj1(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- apply andb_true_iff in Q as[A B];destruct(negb _);assumption.
- apply(Yer mark outside closed _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];cbn[YdYl]in Q;try exact Q;exact(proj1(proj1(andb_true_iff _ _)Q)).
- apply(Yer mark outside closed _ _ _ _ _ _ C H);exact(proj1(proj1(andb_true_iff _ _)Q)).
- discriminate Q.
- discriminate Q.
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
Qed.
Lemma YdYo {F}(s:state 64 F)f args a x rt b y sh:QJ.entry_call s f args a x rt ->QJ.entry_call s f args b y sh ->a=b/\ x=y.
Proof. intros(v&V&L&_)(w&W&R&_);rewrite V in W;injection W as<-;rewrite L in R;now injection R. Qed.
Lemma YdYp {F} p(s:state 64 F)q t r u:code s=Yh ->YdYm p=true ->child_run p s q t ->child_run p s r u ->off q=false ->off r=false ->q=r/\t=u.
Proof.
intros C Safe A B;destruct A;inversion B;subst;cbn[YdYm]in Safe;intros Q R;try solve[split;congruence|apply orb_true_iff in Safe;intuition congruence].
all:try match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh|- _=>first[constr_eq E G;fail 1|destruct(YdYo _ _ _ _ _ _ _ _ _ E G)as[? ?];subst]end.
all:try solve[split;congruence].
all:try solve[apply orb_true_iff in Safe as[Name|Suffix];[match goal with E:QJ.entry_call _ _ _ ?b _ _,No:off ?b=false|- _=>pose proof(Yer mark outside closed _ _ _ _ _ _ C E Name);congruence end|congruence]].
1:rewrite H in H6;injection H6 as<-;split;reflexivity.
all:apply orb_true_iff in Safe as[Name|Suffix];try congruence.
all:match goal with E:QJ.entry_call _ _ _ ?b _ _,N:off ?b=false|- _=>assert(X:off b=true)by(eapply Yer;[exact closed|exact C|exact E|exact Name]);congruence end.
Qed.
End UniqueSite.
End QIW.
Module QOt.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QG Qdw Qb2 Qbi.
Definition YIB(p:prog 64):=match p with|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Definition YYg:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"]).
Example beacon_unique_check:forallb(YaG YIB YYg)(functions guestAst)=true/\
YeY(fun p=>negb(separated YIB YYg p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
End QOt.
Module Qah8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw Qc8 Qch Qam Qml Qae QbT QmO QbW QaXH Qab QaX Qbw QDX QaG QaL QU Qak Qa2 QY Qc5 Qhi QMC Qqt Qah7 QOt QaXz QaP QaS Qdd Qd9 Qbp Qag Qgo Qbc Qa0 QZ Qdg.
Definition YdYq(p:prog 64):=forall F(s first:state 64 F)bo frame,mapped s ->(forall a,cells frame a ->w2n a+8<=w2n bo+32) ->Y90 s bo(w2n bo+88)frame ->caller_path YIB YkM first p s ->Y90 first bo(w2n bo+88)frame.
Lemma YdYr {F} mark target(t:state 64 F)p s:caller_path mark target t p s ->mark p=true ->s=t.
Proof. intro Path;destruct Path;congruence. Qed.
Lemma YdYs:YdYq YkM.
Proof. intros F s first bo fr M Own Start Path;rewrite<-(YdYr _ _ _ _ _ Path eq_refl);exact Start. Qed.
Lemma YdYt a b:YIB(Seq a b)=false ->
(forall F(s t:state 64 F)bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->Y90 s bo(w2n bo+88)frame ->evaluate(a,s)=(None,t) ->Y90 t bo(w2n bo+88)frame) ->YdYq b ->YdYq(Seq a b).
Proof.
intros Off Safe Rest F s first bo fr M Own Live Path;inversion Path;subst;try congruence.
eapply Rest;[eapply YQ;eassumption|exact Own|eapply Safe;eassumption|eassumption].
Qed.
Lemma YdYu off e:32<=off<88 ->forall F(s t:state 64 F)bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->Y90 s bo(w2n bo+88)frame ->evaluate(panLang.Store(Yfs(strlit "bo")off)e,s)=(None,t) ->Y90 t bo(w2n bo+88)frame.
Proof.
intros Offset F s t bo fr M Own(Bo&Floor&Held)Run;pose proof(proj2(Ybl _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]].
assert(Room:w2n bo+88<dimword 64)by(destruct Floor as(h&_&Gap);pose proof(w2n_lt h);lia).
apply(holds_local fr(memory s) (memory t));[|exact Held].
intros x X;apply(Yr6 s t(Yfs(strlit "bo")off)e(bo+n2w off)%w(w2n bo+32)M(YdC s _ _ _ Bo));[rewrite Yq by lia;lia|exact Run|pose proof(Own x X);lia].
Qed.
Lemma YdYv k n sh args b:YdYq b ->YdYq(DecCall n sh(YOw k)args b).
Proof.
intros Next F s first bo fr M Own(Bo&Floor&Held)Way;inversion Way;subst;try discriminate.
lazymatch goal with Call:QJ.entry_call s _ _ ?pc ?ls ?rt,E:evaluate(?p,?en)=(Some(panSem.Return ?rv),?mid),W:caller_path _ _ _ b ?bound|- _=>destruct(Ycuu k s mid _ _ _ _ _ _ fr M Call Floor ltac:(intros x X;pose proof(Own x X);lia)Held E)as(Floor' &Held');pose proof(YAn _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)Call ltac:(destruct k;reflexivity))as Allowed;pose proof(Yar _ _(proj1 block_output_name_checked) (p,en) (proj1 M)Allowed _ _ E)as G;apply(Next F bound first bo fr(YQ _ en _ _ E M)Own);[split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));now rewrite G|exact(conj Floor' Held')]|exact W]end.
Qed.
Lemma YdYw:forall F(s t:state 64 F)bo fr,mapped s ->(forall a,cells fr a ->w2n a+8<=w2n bo+32) ->Y90 s bo(w2n bo+88)fr ->evaluate(YdYd,s)=(None,t) ->Y90 t bo(w2n bo+88)fr.
Proof.
intros F s t bo fr M Own Live Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&_&L&E&_& ->).
assert(Fn:FLOOKUP Yh(strlit "bal_init")=Some([],(Yi guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdYi F(set_locals ls(dec_clock s))mid bo(w2n bo+88)fr rv ltac:(intros x X;pose proof(Own x X);lia)M Live E).
Qed.
Theorem YdYx:YdYq YtQ.
Proof.
repeat first[apply YdYs|apply(YdYv BlockAllocate)|apply(YdYv BlockList)|apply YdYt;[reflexivity|first[apply YdYu;cbn;lia|exact YdYw|intros F s t bo fr M Own Live Run;rewrite evaluate_eqn in Run;injection Run as<-;exact Live]|]].
Qed.
Import Qah5 Qbz.
Definition YdYy:=spine_route YIB YtQ.
Example array_to_beacon_checked:unique_route YdYy YIB YtQ YkM/\
spine_check YdYy YIB YIB YtQ=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YdYz {F}(start first:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YkM first ->lower<=clock first ->exists bo array,FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\memaddrs first(bo+n2w 24)%w/\
Yj first bo 24=panSem.Word array/\w2n bo+88<=w2n array<=w2n Yz/\array=Yab bo(n2w 88).
Proof.
intros M B U P At Cut;destruct array_to_beacon_checked as(Route&Scan).
destruct(YeG _ _ _ _ start first Route(proj1 M)At)as(pub&Pub&Path).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(YdJ _ _ _ _ _ Path)as R.
pose proof(YaE _ _ _ _ R)as Time.
destruct(YdYN start pub lower M B U P Pub ltac:(lia))as(bo&arr&n&hp&_&G&D&Slot&Gap&Fit&H&Hi&Exact).
set(fr:=YiE(bo+n2w 24)%w(panSem.Word arr)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n bo+32)by(intros a ->;rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
assert(Ready:Y90 pub bo(w2n bo+88)fr).
{ split;[exact G|split;[exists hp;split;[exact H|lia]|exact Slot]]. }
destruct(YdYx F pub first bo fr Mp Own Ready(YtK _ _ _ _ _ pub first Route Scan(proj1 Mp)Path))as(Bo&Floor&Cell).
exists bo,arr;split;[exact Bo|split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mp);exact D|split;[exact Cell|split;[lia|exact Exact]]]].
Qed.
End Qah8.
Module QSB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qab Qan QbE Qbj Qgo Qag QZ Qml QaP.
Local Definition pending_publication(p:prog 64):=match p with|Seq(Store _(Var Local k))_=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:YpW pending_publication YtQ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdZ0 input ctxt s0 k rows tx rc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yjf rows ->Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->exists bo,FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\memaddrs rows(bo+n2w 24)%w/\
Yj rows bo 24=Word tx/\w2n YG<=w2n bo/\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(Yko _ _ _ _ _ unique_publication_parent(proj1 M)At eq_refl)as(u&Pub&Edge).
destruct(Ycqx start u M Base Sites Pub)as(bo&arr&w&top& (init&Seen&Heap) &A&_&Bo&Dom&Slot&Gap&_).
destruct(YdKN start init Yas M Base eq_refl Seen)as(ptr&Hp&Low&_).
unfold Yo in Heap;rewrite Heap in Hp;injection Hp as<-.
assert(C:code u=Yh)by exact(YP _ _(proj1 M)_ _ Pub).
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;discriminate Look.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
destruct(Ycql u vs Args)as(n&N& ->).
destruct(Yo3 u _ _ _ _ _ _ _ _ _ C Yew(ex_intro _ _(conj Args(conj Look Tick)))Args)as(Sh&Ls).
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU en z(YGQ n)rv C ltac:(subst;reflexivity)E)as(old&Hp&Space&Cap& -> &Mem&G)end.
unfold Ya in Tx;cbn[set_var set_locals locals]in Tx;rewrite FLOOKUP_UPDATE,A in Tx;injection Tx as<-.
exists bo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;split;[exact Bo|].
split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2(path_mapped _ _ _ _ M Pub));exact Dom|].
unfold Yj in*;cbn[set_var set_locals memory];rewrite Mem;auto.
Qed.
End QSB.
Module Qah9.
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
Import QY Qde QwB Qak QnO QaG QaL QU Qc5 QqZ QCm QSt Qg5 QXq Qaw QZ.
Open Scope N_scope.
Local Opaque evaluate.
Definition YdZ1 off high:exp 64:=Op asm.Add([Ya9(strlit "bo")off;Panop Mul[loc "index";panLang.Const(n2w 16)]]++(if high:bool then[panLang.Const(n2w 8)]else[])).
Definition YdZ2 off key high:prog 64:=Store(YdZ1 off high)
(RField(if high:bool then 1 else 0)(Var Local key)).
Lemma YdZ3 {F}(s:state 64 F)bo arr idx off high:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yj s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->eval s(YdZ1 off high)=Some(ValWord(if high then(Yng arr idx+n2w 8)%w else Yng arr idx)).
Proof.
intros B D W I;pose proof(YLf s(Yfs(strlit "bo")off)_ _(YdC _ _ _ _ B)D W)as R.
change(eval s(Ya9(strlit "bo")off)=Some(ValWord arr))in R.
unfold YdZ1;remember(Ya9(strlit "bo")off)as e in*.
destruct high;cbn[List.app eval OPT_MMAP loc];rewrite R,I.
- change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(arr+(idx*n2w 16+n2w 0))%w)=Some(ValWord(arr+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YdZ4 {F}(s u t:state 64 F)bo arr idx off key ptr len:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yj s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>Yng arr idx ->evaluate(YdZ2 off key false,s)=(None,u) ->evaluate(YdZ2 off key true,u)=(None,t) ->let dst:=Yng arr idx in memory t dst=Word ptr/\memory t(dst+n2w 8)%w=Word len/\
forall a,a<>dst ->a<>(dst+n2w 8)%w ->memory t a=memory s a.
Proof.
intros B D W I Pair Sep First Second;cbn zeta.
assert(V:eval s(RField 0(Var Local key))=Some(ValWord ptr))by(cbn[eval];rewrite Pair;reflexivity).
destruct(YbK _ _ _ _ _ _(YdZ3 s bo arr idx off false B D W I)V First)as(_&Ptr&Kept).
destruct(Ybl _ _ _ _ First)as[L G].
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(now rewrite G).
assert(Du:memaddrs u(bo+n2w off)%w)by(now rewrite(proj1(evaluate_invariants _ _ _ _ First))).
assert(Wu:Yj u bo off=Word arr)by(unfold Yj;rewrite Kept by exact Sep;exact W).
assert(Iu:Ya u(strlit "index")idx)by(unfold Ya;rewrite L;exact I).
assert(Vu:eval u(RField 1(Var Local key))=Some(ValWord len))by(cbn[eval];rewrite L,Pair;reflexivity).
destruct(YbK _ _ _ _ _ _(YdZ3 u bo arr idx off true Bu Du Wu Iu)Vu Second)as(_&Len&Kept2).
assert(Ne:forall a:word 64,a<>(a+n2w 8)%w).
{ intros a E;apply(f_equal(fun x=>(x-a)%w))in E;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in E;discriminate. }
split;[rewrite Kept2 by apply Ne;exact Ptr|split;[exact Len|intros a X Y;exact(eq_trans(Kept2 a Y)(Kept a X))]].
Qed.
End Qah9.
Module QahA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qah9 QSI QfD QeV QfW QwB QU Qde QY QaP.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdZ5 {F}(s u t:state 64 F)bo arr h i off key ptr len frame:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yj s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>Yng arr(n2w i) ->w2n arr+16*(i+1)<=w2n h ->YtX h ptr len ->len<>n2w 0 ->YoF s arr h i ->holds frame(memory s) ->Yin(cells frame)(fun a=>a=(arr+n2w(16*i))%w \/a=YpY arr i) ->evaluate(YdZ2 off key false,s)=(None,u) ->evaluate(YdZ2 off key true,u)=(None,t) ->YoF t arr h(i+1) /\holds frame(memory t).
Proof.
intros Bo D W Ix Value Away Room Range Nonzero Prefix Frame Sep First Second.
destruct(YdZ4 s u t bo arr(n2w i)off key ptr len Bo D W Ix Value Away First Second)as(Ptr&Len&Other).
destruct(YzD arr i 8)as[Low High];rewrite N.mul_comm in Low,High.
rewrite Low in Ptr;rewrite High in Len;rewrite High,Low in Other.
split.
- exact(YdTh s t arr h i ptr len Room Prefix Range Nonzero Ptr Len Other).
- eapply(Y3k frame _(memory s)(memory t));[|exact Sep|exact Frame].
intros a Out;apply Other;tauto.
Qed.
End QahA.
Module QUm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qah9 QSI QfD QeV QfW QwB QU Qde QY QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QahA QZ.
Lemma YdZ6 arr h n a:cells(Y7g arr h n)a ->w2n arr+16*n<=w2n h ->w2n arr<=w2n a/\w2n a+8<=w2n arr+16*n.
Proof.
intros(j&J& [->| ->])Fit.
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt h);lia);lia.
- unfold YpY;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma YdZ7 src other h i k:w2n src+16*(i+1)<=w2n h ->w2n other+16*k<=w2n h ->
(w2n src+16*(i+1)<=w2n other \/w2n other+16*k<=w2n src) ->Yin(cells(Y7g other h k))(fun a=>a=(src+n2w(16*i))%w \/a=YpY src i).
Proof.
intros Fit Other Order a Cell Write;pose proof(YdZ6 _ _ _ _ Cell Other)as Old.
assert(New:cells(Y7g src h(i+1))a)by(exists i;split;[lia|exact Write]).
pose proof(YdZ6 _ _ _ _ New Fit);lia.
Qed.
Theorem YdZ8 {F}(s u t:state 64 F)bo arr other mark i k off key ptr len:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yj s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>Yng arr(n2w i) ->w2n arr+16*(i+1)<=w2n mark ->w2n other+16*k<=w2n mark ->
(w2n arr+16*(i+1)<=w2n other \/w2n other+16*k<=w2n arr) ->YtX mark ptr len ->len<>n2w 0 ->YoF s arr mark i ->YoF s other mark k ->evaluate(YdZ2 off key false,s)=(None,u) ->evaluate(YdZ2 off key true,u)=(None,t) ->YoF t arr mark(i+1) /\YoF t other mark k.
Proof.
intros Bo Slot Array Ix Value Away Fit Room Order Range Nz Prefix Other First Second.
exact(YdZ5 s u t bo arr mark i off key ptr len(Y7g other mark k)Bo Slot Array Ix Value Away Fit Range Nz Prefix Other(YdZ7 arr other mark i k Fit Room Order)First Second).
Qed.
End QUm.
Module QahB.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QaD1 QagZ QUI QpH QfD QaTY QQ Qae QbH Qan Qcd QZ Qad Qau QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Lemma YdZ9(n:N):1<=n<=heapEnd ->w2n(n2w n:word 64)=n/\(n2w n:word 64)<>n2w 0.
Proof.
intros Range;assert(Hi:heapEnd<dimword 64)by(vm_compute;reflexivity).
assert(E:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;lia).
split;[exact E|intro Z;apply(f_equal w2n)in Z;rewrite E in Z;change(n=0)in Z;lia].
Qed.
Theorem YdZA {F}(s t:state 64 F)hp fp sp mark ret:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n YG<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yz ->evaluate(Yi guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YtX mark ptr len/\len<>n2w 0.
Proof.
intros M A O Low Room Cap Run;destruct(Ycj9 s t hp fp sp ret M A O Run)as[Result _].
assert(Floor:256<=w2n hp)by(change(w2n YG)with 2701132496 in Low;lia).
destruct(Result Floor)as(ptr&n&Bound&Size& ->);destruct(YdZ9 n Size)as[E Nz].
exists ptr,(n2w n);split;[reflexivity|split;[apply Ycfo;lia|exact Nz]].
Qed.
Theorem YdZB {F}(s t:state 64 F)hp st pad front mark ret:mapped s ->Yo s hp ->Yb5 s st pad front ->w2n YG<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yz ->evaluate(Yi guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YtX mark ptr len/\len<>n2w 0.
Proof.
intros M H S Low Room Cap Run;destruct(YdWs s t hp st pad front ret M H ltac:(lia)S Run)as[Result _].
assert(Floor:64<=w2n hp)by(change(w2n YG)with 2701132496 in Low;lia).
destruct(Result eq_refl eq_refl Floor)as(ptr&n&Dest&Size& ->);destruct(YdZ9 n Size)as[E Nz].
assert(P:w2n hp<=w2n ptr<=w2n hp+1).
{ destruct Dest as[->| ->];[lia|rewrite Yq by(pose proof(w2n_lt mark);lia);lia]. }
exists ptr,(n2w n);split;[reflexivity|split;[apply Ycfo;lia|exact Nz]].
Qed.
End QahB.
Module QahC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhm QaO.
Import extra.
Import QaN QJ.
Local Opaque evaluate.
Lemma YdZC {F} k sh f args p q tail(s t:state 64 F)ret vs pc ls rt val z mid after:let binding:=DecCall k sh f args(Seq p(Seq q tail))in let bound:=set_var k val(set_locals(locals s)z)in
evaluate(binding,s)=(Some(panSem.Return ret),t) ->OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->evaluate(p,bound)=(None,mid) ->evaluate(q,mid)=(None,after) ->reached binding s tail after.
Proof.
intros binding bound Run A L Body First Second.
destruct(Yyx _ _ _ _ _ _ _ _ _ _(reached_root binding s)Run)as(vals&pc' &ls' &rt' &val' &z' &last&A' &L' &_&Body' &At&_).
rewrite A in A';injection A' as<-;rewrite L in L';injection L' as<- <- <-;rewrite Body in Body';injection Body' as<- <-.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
Qed.
End QahC.
Module QahD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qah9 QSI QfD QeV QfW QwB QU Qde QY QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QUm QahA QahB QpH Qml QqZ QJ QQ QN Qam QaB Qaw QSX QZ Qau Qad Qae Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yh.
Import QahC QaL.
Theorem YdZD {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yj s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->w2n YG<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yz ->YNV s tx rc mark i ->evaluate(YbDr,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached YbDr s Ytr v/\Ya v(strlit "index")(n2w i) /\evaluate(Ytr,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish/\
YoF v tx mark(i+1) /\YoF v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Room Cap[Tx Rc]Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&finish&Args&Look&Wrap&End& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_transaction")=Some([(strlit "tx",One)],(Yi guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YdZA en z hp fp sp mark val M A O Front Room Cap Wrap)as(ptr&len& -> &Range&Nz).
set(u:=set_var(strlit "enc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in*.
destruct(proj2(Ycj9 en z hp fp sp _ M A O Wrap))as(next&P&Ord&Grow&Keep).
assert(Old:forall arr,w2n arr+16*i<=w2n hp ->YoF s arr mark i ->YoF u arr mark i).
{ intros arr Bound H;apply(holds_local(Y7g arr mark i)(memory s)(memory u));[|exact H].
intros a Cell;apply Keep;pose proof(YdZ6 arr mark i a Cell ltac:(lia));lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(YcjB en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yj u bo 24=Word tx).
{ unfold Yj;change(memory z(bo+n2w 24)%w=Word tx);rewrite Keep;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Du:memaddrs u(bo+n2w 24)%w)by(change(memaddrs z(bo+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(YZg false)_ u finish ret eq_refl End)as(mid&First&Rest).
destruct(YaD(YZg true)_ mid finish ret eq_refl Rest)as(v&Second&Tail).
assert(Away:(bo+n2w 24)%w<>Yng tx(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(YzD tx i 8)),!Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply YdZC;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[unfold Ya;rewrite(proj1(Ybl _ _ _ _ Second)),(proj1(Ybl _ _ _ _ First));exact Iu|].
split;[exact Tail|split;[reflexivity|]].
exact(YdZ8 u mid v bo tx rc mark i i 24(strlit "enc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_introl Order)Range Nz(Old tx ltac:(lia)Tx) (Old rc Fit Rc)First Second).
Qed.
End QahD.
Module QahE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qah9 QSI QfD QeV QfW QwB QU Qde QY QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QUm QahA QahB QpH Qml QqZ QJ QQ QN Qam QaB Qaw QSX QZ Qau Qad Qae Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yh.
Import QahC QahD QmS Qab Qaa Qaf.
Theorem YdZE {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yj s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->w2n YG<=w2n hp ->w2n mark<=w2n Yz ->
(forall enc next,reached Yai s YbDr enc ->Yo enc next ->w2n next+17<=w2n mark) ->YNV s tx rc mark i ->evaluate(Yai,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached Yai s Ytr v/\Ya v(strlit "index")(n2w i) /\evaluate(Ytr,v)=(Some(panSem.Return ret),finish) /\
memory t=memory finish/\YoF v tx mark(i+1) /\YoF v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Cap Room[T R]Run.
destruct(YbDt s t ret M Run)as(enc&Site&Whole&Loc&Gb&Old).
assert(Cell:w2n(bo+n2w 24)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
destruct(Old _ hp fp sp A O Cell)as(next&P&Ord&Grow&Same).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(DomE:memaddrs enc(bo+n2w 24)%w)by(rewrite(proj2 Me),<-(proj2 M);exact Dom).
assert(SlotE:Yj enc bo 24=Word tx)by(unfold Yj;rewrite Same;exact Slot).
assert(IndexE:Ya enc(strlit "index")(n2w i))by(unfold Ya;rewrite Loc;exact Index).
assert(Keep:forall arr,w2n arr+16*i<=w2n hp ->YoF s arr mark i ->YoF enc arr mark i).
{ intros arr Span Init;apply(holds_local(Y7g arr mark i)(memory s)(memory enc));[|exact Init].
intros a Owned;pose proof(YdZ6 arr mark i a Owned ltac:(specialize(Room enc next Site(proj1 P));lia)).
destruct(Old a hp fp sp A O ltac:(lia))as(_&_&_&_&Ecell);exact Ecell. }
destruct(YdZD enc t ret bo tx rc mark next fp sp i Me P Ord(eq_trans Gb Bo)DomE SlotE IndexE BoLow Order ltac:(lia)ltac:(lia) (Room enc next Site(proj1 P))Cap(conj(Keep tx ltac:(lia)T)(Keep rc Fit R))Whole)as(v&finish&At&IndexV&Tail&End&Pair).
exists v,finish;exact(conj(Yn _ _ _ _ _ _ Site At)(conj IndexV(conj Tail(conj End Pair)))).
Qed.
End QahE.
Module QxT.
Import QcV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qah9 QSI QfD QeV QfW QwB QU Qde QY QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QUm QahA QahB QpH Qml QqZ QJ QQ QN Qam QaB Qaw QSX QZ Qau Qad Qae Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yh.
Import QUI Qcd ProtectedGlobal Qa2 Qa4 QaN.
Definition YwZ:=match find_binding(strlit "rc")Yeu with Some p=>p|_=>Skip end.
Definition Ytx:=match YwZ with DecCall _ _ _ _(Seq _(Seq _ tl))=>tl|_=>Skip end.
Local Lemma YdZF {F}:@global_frame(strlit "bo")F(Yi guestFn_encode_receipt).
Proof. apply(YbI _ _(Ybx _ 16));vm_compute;reflexivity. Qed.
Import QahC.
Theorem YdZG {F}(s t:state 64 F)ret bo tx rc mark hp st pad front i:mapped s ->Yo s hp ->Yb5 s st pad front ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 32)%w ->Yj s bo 32=Word rc ->Ya s(strlit "index")(n2w i) ->w2n front<=w2n bo ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*(i+1)<=w2n hp ->w2n YG<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yz ->YoF s tx mark(i+1) ->YoF s rc mark i ->evaluate(YwZ,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached YwZ s Ytx v/\evaluate(Ytx,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish/\
YNV v tx rc mark(i+1).
Proof.
intros M A O Bo Dom Slot Index Floor BoLow Order Fit Front Room Cap Tx Rc Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&finish&Args&Look&Wrap&End& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YdZB en z hp st pad front mark val M A O Front Room Cap Wrap)as(ptr&len& -> &Range&Nz).
set(u:=set_var(strlit "rc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in*.
pose proof(YdWt en z hp st pad front _ M A ltac:(lia)O Wrap)as Keep.
assert(Old:forall arr k,w2n front<=w2n arr ->w2n arr+16*k<=w2n hp ->YoF s arr mark k ->YoF u arr mark k).
{ intros arr k Low Bound H;apply(holds_local(Y7g arr mark k)(memory s)(memory u));[|exact H].
intros a Cell;pose proof(YdZ6 arr mark k a Cell ltac:(lia));apply Keep;lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(YdZF en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yj u bo 32=Word rc).
{ unfold Yj;change(memory z(bo+n2w 32)%w=Word rc);rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Du:memaddrs u(bo+n2w 32)%w)by(change(memaddrs z(bo+n2w 32)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "rc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(YdZ2 32(strlit "rc")false)_ u finish ret eq_refl End)as(mid&First&Rest).
destruct(YaD(YdZ2 32(strlit "rc")true)_ mid finish ret eq_refl Rest)as(v&Second&Tail).
assert(Away:(bo+n2w 32)%w<>Yng rc(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(YzD rc i 8)),!Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply YdZC;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[exact Tail|split;[reflexivity|]].
destruct(YdZ8 u mid v bo rc tx mark i(i+1)32(strlit "rc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_intror Order)Range Nz(Old rc i ltac:(lia)ltac:(lia)Rc) (Old tx(i+1)ltac:(lia)ltac:(lia)Tx)First Second)as(R&T);exact(conj T R).
Qed.
End QxT.
Module QUz.
Import QcV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qah9 QSI QfD QeV QfW QwB QU Qde QY QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QUm QahA QahB QpH Qml QqZ QJ QQ QN Qam QaB Qaw QSX QZ Qau Qad Qae Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Import QxT QaN QmO Qe8 Qah.
Example receipt_after_transaction_stores:prefix_target(Yu0(strlit "rc"))[strlit "index"]Ytr=Some YwZ.
Proof. vm_compute;reflexivity. Qed.
Theorem YdZH {F}(s t:state 64 F)ret:evaluate(Ytr,s)=(Some(panSem.Return ret),t) ->exists u last,caller_path(Yu0(strlit "rc"))YwZ u Ytr s/\
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index") /\
evaluate(YwZ,u)=(Some(panSem.Return ret),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros Run;destruct(YgK _ _ _ _ receipt_after_transaction_stores Ytr s s t ret(reached_root _ _)Run)as(u&last&Cut&At&Slots&End).
destruct(YrC _ _ _ _ _ Cut _ _ End)as(finish&Body&Mg);rewrite Run in Body;injection Body as<-.
exists u,last;split;[exact Cut|split;[apply Slots;auto with datatypes|split;[exact End|]]].
split;[exact(eq_sym(f_equal fst Mg))|exact(eq_sym(f_equal snd Mg))].
Qed.
End QUz.
Module QUx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qah9 QSI QfD QeV QfW QwB QU Qde QY QaP.
Open Scope N_scope.
Local Opaque evaluate.
Import QUm QahA QahB QpH Qml QqZ QJ QQ QN Qam QaB Qaw QSX QZ Qau Qad Qae Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yh.
Import QahC QahD QmS Qab Qaa Qaf.
Import QahE QUz QxT QaN QmO QtI Qao SiteTracker Qcd.
Definition YdZI {F}(s:state 64 F)tx rc(mark:word 64)i:=exists bo hp fp sp,YaK s hp fp sp/\Ybz hp fp sp/\FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\
memaddrs s(bo+n2w 24)%w/\Yj s bo 24=Word tx/\w2n bo+88<=w2n tx/\
w2n tx+16*(i+1)<=w2n rc/\w2n rc+16*i<=w2n hp/\w2n YG<=w2n hp/\w2n mark<=w2n Yz/\
(forall enc next,reached Yai s YbDr enc ->Yo enc next ->w2n next+17<=w2n mark) /\
(forall u,reached Yai s YwZ u ->exists heap st pad front,Yo u heap/\Yb5 u st pad front/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 32)%w/\Yj u bo 32=Word rc/\w2n front<=w2n bo/\w2n rc+16*(i+1)<=w2n heap/\
w2n YG<=w2n heap/\w2n heap+9<=w2n mark).
Definition YdZJ {F}(s:state 64 F)tx rc mark i:=
(forall v u,reached Yai s Ytr v ->caller_path(Yu0(strlit "rc"))YwZ u Ytr v ->YoF v tx mark(i+1) ->YoF v rc mark i ->YoF u tx mark(i+1) /\YoF u rc mark i) /\
(forall v finish ret,reached Yai s Ytx v ->evaluate(Ytx,v)=(Some(panSem.Return ret),finish) ->YNV v tx rc mark(i+1) ->YNV finish tx rc mark(i+1)).
Theorem YdZK {F}(s t:state 64 F)ret tx rc mark i:mapped s ->Ya s(strlit "index")(n2w i) ->YdZI s tx rc mark i ->YdZJ s tx rc mark i ->YNV s tx rc mark i ->evaluate(Yai,s)=(Some(panSem.Return ret),t) ->YNV t tx rc mark(i+1).
Proof.
intros M Index(bo&hp&fp&sp&A&O&Bo&Dom&Slot&BL&Order&Fit&Front&Cap&Room&Layout) [Middle Suffix]Initial Run.
destruct(YdZE s t ret bo tx rc mark hp fp sp i M A O Bo Dom Slot Index BL Order Fit Front Cap Room Initial Run)as(v&end1&At&Iv&Tail&Mt&Tx&Rc).
destruct(YdZH v end1 ret Tail)as(u&last&Cut&Lu&Receipt&Ml&_).
assert(AtU:reached Yai s YwZ u)by(eapply Yn;[exact At|apply Yac;exact(YCJ _ _ _ _ _ Cut)]).
destruct(Layout u AtU)as(heap&st&pad&front&H&Scr&Bu&Du&SlotU&Floor&FitU&FrontU&RoomU).
destruct(Middle v u At Cut Tx Rc)as(Tu&Ru).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold Ya;rewrite Lu;exact Iv).
destruct(YdZG u last ret bo tx rc mark heap st pad front i(path_mapped _ _ _ _ M AtU)H Scr Bu Du SlotU Iu Floor BL Order FitU FrontU RoomU Cap Tu Ru Receipt)as(w&finish&Step&End&Mw&Pair).
pose proof(Suffix w finish ret(Yn _ _ _ _ _ _ AtU Step)End Pair)as Kept.
unfold YNV,YoF in*;rewrite Mt,<-Ml,Mw;exact Kept.
Qed.
End QUx.
Module QahF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam Qcd Qmd QfE QeB QDz QbT Qgo Qbi QaT Qc1 Qeu QcG QaS Qcw Qai Qkr QjL QaXH Qau Qad QQ Qag Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj.
Local Opaque guestAst Yh Ybf.
 
Import Qsv Qan Qkc Qcd Qaa.
Theorem YdZL {F}(s u v:state 64 F)p q:mapped s ->base_addr s=n2w sourceBase ->Yh2 p=true ->reached QG.entry_call s p u ->reached p u q v ->Yb5 v Yc9 Yc8 YG.
Proof.
intros M Base Mark Path Child;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(first&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YdKM Yf3 _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdKM Ymr _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdKM YmX _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge q v(Qaa.Yn _ _ _ _ _ _ T3 Child)).
Qed.
End QahF.
Module QUn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ Qml QaP QbW Qam QDX QVE Qau QaXF QUx QxT Qkr QcG Qc4 Qeu QahF Qc1 QaS Qbi Qcd Qab.
Local Definition YdZM(p:prog 64):=Yvl p||match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rc" /\f=strlit "encode_receipt")|_=>false end.
Local Example outside_heap_writers:forallb(YaG YdZM QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_after_output:forallb(cut_entry Yh2 Yvl Yvc)(functions guestAst)=true/\
Yfc Yh2 Yvl Yvc QG.entry_call=true/\
Yfc Yh2 Yvl Yvc Yai=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdZN input ctxt s0 k rows en top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yjf rows ->reached Yjf rows Yai en ->Yo rows top ->w2n top<=w2n Yz ->
(exists hp fp sp,YaK en hp fp sp/\Ybz hp fp sp/\w2n top<=w2n hp) /\
forall u,reached Yai en YwZ u ->exists hp,Yo u hp/\w2n top<=w2n hp<=w2n Yz/\
Yb5 u Yc9 Yc8 YG.
Proof.
intros D start Sites Rows Within Top Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Rows Within)as At.
assert(Floor:YaJ(w2n top)(globals rows))by(exists top;split;[exact Top|lia]).
assert(Heap:forall p u,reached Yjf rows p u ->YdZM p=true ->exists hp,Yo u hp/\w2n top<=w2n hp<=w2n Yz).
{ intros p u Site Mark;exact(Yph YdZM Yjf rows u p(w2n top)outside_heap_writers(YP _ _(proj1 M)_ _ Rows)ltac:(pose proof receipt_array_cuts;tauto)Floor Site Mark). }
split.
- destruct(Ycqb start en M Base Sites At)as(hp&fp&sp&Ptr&Ord).
destruct(Heap _ _ Within eq_refl)as(h&H&Low&_).
pose proof(proj1 Ptr)as P;change(Yo en hp)in P;unfold Yo in H,P;rewrite P in H;injection H as<-.
exists hp,fp,sp;auto.
- intros u Visit;destruct(Heap _ _(Yn _ _ _ _ _ _ Within Visit)eq_refl)as(hp&H&B).
exists hp;split;[exact H|split;[exact B|]].
destruct body_after_output as(Closed&Root&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&s&Mark&Seen&Path).
exact(YdZL start s u p YwZ M Base Mark Seen(Yn _ _ _ _ _ _ Path Visit)).
Qed.
End QUn.
Module QUM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ Qml QaP QSB QbW Qam QDX.
Theorem YdZO input ctxt s0 k rows en tx rc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yjf rows ->Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->reached Yjf rows Yai en ->exists bo published,reached Yjf rows Y2K published/\reached Y2K published Yai en/\
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) /\memaddrs published(bo+n2w 24)%w/\
memaddrs published(bo+n2w 32)%w/\Yj published bo 24=Word tx/\Yj published bo 32=Word rc/\
w2n YG<=w2n bo/\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc To.
destruct(YdZ0 input ctxt s0 k rows tx rc D Sites At Tx Rc)as(bo&Bo&Dom&Slot&Front&Gap).
pose proof receipt_array_cuts as(_&_&_&_&_&_&_&Shape).
rewrite Shape in To.
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(q&t&Edge&Way)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Put)].
{ destruct(Ya2 _ _ _ _ Way)as[(Bad&_)|(p&u&E&_)];[discriminate Bad|inversion E]. }
destruct(YbK rows t _(Var Local(strlit "rcs"))_ rc(YdC rows _ _ 32 Bo)Rc Put)as(Address&Written&Other).
assert(Diff:(bo+n2w 24)%w<>(bo+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt tx);lia);lia).
destruct(Ybl _ _ _ _ Put)as(_&G).
exists bo,t;split;[rewrite Shape;eapply reached_child;[apply reached_root|exact Edge]|].
split;[exact Way|rewrite G;split;[exact Bo|]].
rewrite(proj1(evaluate_invariants _ _ _ _ Put));split;[exact Dom|split;[exact Address|]].
unfold Yj in*;rewrite Other by exact Diff;auto.
Qed.
End QUM.
Module QUs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM QUx QxT Qkr Qab QUl Qcd Qml.
Definition YdZP {F}(rows en:state 64 F)tx rc:=forall bo published,reached Yjf rows Y2K published ->reached Y2K published Yai en ->FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) ->Yj published bo 24=Word tx ->Yj published bo 32=Word rc ->Yj en bo 24=Word tx/\forall u,reached Yai en YwZ u ->Yj u bo 32=Word rc.
Definition YdZQ {F}(en:state 64 F)(mark:word 64):=
(forall u hp,reached Yai en YbDr u ->Yo u hp ->w2n hp+17<=w2n mark) /\
(forall u hp,reached Yai en YwZ u ->Yo u hp ->w2n hp+9<=w2n mark).
Theorem YdZR input ctxt s0 k rows en caller site tx rc mark top n i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yjf rows ->reached Yjf rows Yai en ->lreach Yjf rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->i<n ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yo rows top ->w2n top<=w2n mark<=w2n Yz ->YdZP rows en tx rc ->YdZQ en mark ->YdZI en tx rc mark i.
Proof.
intros D start Sites Rows Within Path Tx Rc I Gap End Top Cap Survive[TxRoom RcRoom].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Loc:forall k,In k[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)k=FLOOKUP(locals rows)k).
{ intros k0 A;apply(YiR k0 Yjf rows site caller);[|exact Path].
exact(proj1(forallb_forall _ _)QUl.receipt_tail_slots k0 A). }
unfold Ya in Tx,Rc;rewrite Loc in Tx,Rc by(cbn;auto).
destruct(YdZO input ctxt s0 k rows en tx rc D Sites Rows Tx Rc Within)as(bo&pub&Edge&To&Bo&D24&D32&T24&T32&Front&Left).
destruct(YdZN input ctxt s0 k rows en top D Sites Rows Within Top ltac:(lia))as((hp&fp&sp&P&O&High) &Geom).
specialize(Survive bo pub Edge To Bo T24 T32)as(T&R).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rows Edge))as C.
assert(Globals:forall p z,reached Y2K pub p z ->FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo)).
{ intros p z At;rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yny Y2K=true)At));exact Bo. }
assert(Domain:forall p z,reached Y2K pub p z ->memaddrs z=memaddrs pub).
{ intros p z At;pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rows Edge))as Mp.
rewrite(proj2(path_mapped _ _ _ _ Mp At));exact(eq_sym(proj2 Mp)). }
exists bo,hp,fp,sp;split;[exact P|split;[exact O|split;[exact(Globals _ _ To)|]]].
rewrite(Domain _ _ To);split;[exact D24|split;[exact T|split;[exact Left|]]].
split;[lia|split;[lia|split;[lia|split;[lia|split;[exact TxRoom|]]]]].
intros u Visit;destruct(Geom u Visit)as(h&H&B&Layout).
pose proof(Yn _ _ _ _ _ _ To Visit)as A.
exists h,Yc9,Yc8,YG.
rewrite(Domain _ _ A);split;[exact H|split;[exact Layout|split;[exact(Globals _ _ A)|split;[exact D32|]]]].
split;[exact(R _ Visit)|split;[exact Front|split;[lia|split;[lia|exact(RcRoom _ _ Visit H)]]]].
Qed.
End QUs.
Module QahG.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qab QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qcf Qbz Qfj Qau Qag QhM QbW QeC Qgz QbT QhY Qb2 QhR Qhc QhZ QhP QeR Qfx QhL Qac Qaz Qas Qb7 QeS Qev Qf0 QaD QGa.
Import Qbs Qff Qcq QfA QaI Qa9 QeB Qd4 Qar Qdw Qdp Qex Qc8 Qch Qai QVz Qoy Qaq Qa3 Qd7 Qhp Qhh QhV QhX Qah5 Qah8 QaXz QbB QJy Qqt QOt QmO QMC QZ QaP QaS QDX Qam Qaf QaN Qak QaX Qbw Qd9 Qbp Qaw Qae Qbc.
Import QUs QxT Qml Qcn Qqp Qld Qbj.
Definition YdZS(p:prog 64):=p=YbDr \/p=YwZ.
Theorem YdZT {F}(s t:state 64 F)p hp ret:YdZS p ->code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp)(globals t).
Proof.
intros[->| ->]C H Cap Run;lazymatch type of Run with evaluate(?q,_)=_=>refine(Yhw q s t(w2n hp)ret C eq_refl eq_refl eq_refl _ Run)end.
all:exists hp;split;[exact H|lia].
Qed.
End QahG.
Module Q6y.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbw QbC Qax QN QT Q1S Qbj.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&checked_binding_spine b|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f&&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,code s=Yh ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(Yfi _ _ _ _ C Edge)as Cu;cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem YdZU {F} p(s u v:state 64 F)goal:checked_binding_spine p=true ->code s=Yh ->mark goal=true ->reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAP;[exact(binding_spine_path p Q s u goal C A Mark)|exact(binding_spine_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Q6y.
Module QahH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC QaX Qaa.
Fixpoint route_root_checks(ds:list lexical_edge)(mark:prog 64->bool)(root:prog 64):bool:=match ds with|[]=>true|_::rest=>let tag:=YNY rest mark in
negb(tag root) &&excludes_site(YhY tag(Yi4 tag))(fun _=>true)root&&route_root_checks rest mark root end.
Theorem YdZV {F} ds mark body goal root(start entry last:state 64 F):unique_route ds mark body goal ->route_root_checks ds mark root=true ->code start=Yh ->reached QG.entry_call start root entry ->reached root entry goal last ->exists s,reached root entry body s/\follows_route ds body s goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p U Checks C Base Reach.
- destruct U as[->_];exists last;split;[exact Reach|split;reflexivity].
- cbn[unique_route]in U;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct U as[((Decl&Parents) &Only&_&_)Tail].
cbn[route_root_checks]in Checks;apply andb_true_iff in Checks as[Q More];apply andb_true_iff in Q as[Off OK];apply Bool.negb_true_iff in Off.
destruct(IH b Tail More C Base Reach)as(u&At&Steps).
destruct(Yf2 _ _ _ Decl Parents root entry u b(YP _ _ C _ _ Base)OK Off At(YbQg _ _ _ _ Tail))as(a&s&V&Step& [Marked|(f&args&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(Yc4(Yi4(YNY rest mark))_ _ _ _ C(Yn _ _ _ _ _ _ Base V)Marked)as In;rewrite Only in In;destruct In as[<-|[]].
exists s;split;[exact V|exists b,u;auto].
Qed.
End QahH.
Module QahI.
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
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qml QpH.
Definition YdZW(p:prog 64):=match p with DecCall k _ f _(Seq(Store _(RField 0(Var Local n)))_)=>bool_decide(k=strlit "enc") &&bool_decide(f=strlit "encode_transaction") &&bool_decide(n=strlit "enc")|_=>false end.
End QahI.
Module Q6t.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qab QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qcf Qbz Qfj Qau Qag QhM QbW QeC Qgz QbT QhY Qb2 QhR Qhc QhZ QhP QeR Qfx QhL Qac Qaz Qas Qb7 QeS Qev Qf0 QaD QGa.
Import Qbs Qff Qcq QfA QaI Qa9 QeB Qd4 Qar Qdw Qdp Qex Qc8 Qch Qai QVz Qoy Qaq Qa3 Qd7 Qhp Qhh QhV QhX Qah5 Qah8 QaXz QbB QJy Qqt QOt QmO QMC QZ QaP QaS QDX Qam Qaf QaN Qak QaX Qbw Qd9 Qbp Qaw Qae Qbc.
Import QUs QxT Qml Qcn Qqp Qld Qbj.
Import QahG Q6y QAm QQC Qdg QahH QahI Qe8.
Definition YdZX(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rc") &&bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition encoder_mark(tx:bool):prog 64->bool:=if tx then YdZW else YdZX.
Definition YdZY(tx:bool):=if tx then YbDr else YwZ.
Example encoder_spines:forall tx,let mark:=encoder_mark tx in let site:=YdZY tx in
forallb(YaG mark YxP)(functions guestAst)=true/\
checked_binding_spine mark YxP Yai=true/\mark site=true/\
prefix_target mark[]Yai=Some site.
Proof. intros[];vm_compute;repeat split;reflexivity. Qed.
Theorem YdZZ {F}tx(s t u:state 64 F)ret:code s=Yh ->reached Yai s(YdZY tx)u ->evaluate(Yai,s)=(Some(panSem.Return ret),t) ->exists last,evaluate(YdZY tx,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
intros C At Run;destruct(encoder_spines tx)as(Closed&Scan&Name&Route).
destruct(YgK _ _ _ _ Route Yai s s t ret(reached_root _ _)Run)as(enc&last&Way&Visit&Slots&Eval).
destruct(YrC _ _ _ _ _ Way _ _ Eval)as(finish&Body&Mg);rewrite Run in Body;injection Body as<-.
pose proof(YdZU(encoder_mark tx)YxP Closed Yai s u enc(YdZY tx)Scan C Name At Visit)as ->.
exists last;exact(conj Eval(f_equal snd Mg)).
Qed.
Import QUn.
Definition YdZa {F}(last:state 64 F)(mark:word 64):=forall endp,Yo last endp ->w2n endp<=w2n Yz ->w2n endp+17<=w2n mark.
Theorem YdZb input ctxt s0 k rows en last top mark ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yjf rows ->reached Yjf rows Yai en ->Yo rows top ->w2n top<=w2n Yz ->evaluate(Yai,en)=(Some(panSem.Return ret),last) ->YdZa last mark ->YdZQ en mark.
Proof.
intros D start Sites Rows En H Cap Run Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rows En))as Me.
destruct(YdZN input ctxt s0 k rows en top D Sites Rows En H Cap)as((hp&fp&sp&P&O&_) &Receipt).
assert(Bound:forall tx u next,reached Yai en(YdZY tx)u ->Yo u next ->w2n next<=w2n Yz ->w2n next+17<=w2n mark).
{ intros tx u next Visit Heap Limit;destruct(YdZZ tx en last u ret(proj1 Me)Visit Run)as(z&Tail&Frame).
destruct(YdZT u z(YdZY tx)next ret ltac:(destruct tx;[left|right];reflexivity) (YP _ _(proj1 Me)_ _ Visit)Heap Limit Tail)as(endp&Ptr&Grow&LimitEnd);rewrite<-Frame in Ptr;specialize(Room endp Ptr LimitEnd);lia. }
split;intros u next Visit Heap.
- destruct(YbDt en last ret Me Run)as(enc&Site&_&_&_&Old).
destruct(encoder_spines true)as(Closed&Scan&Name&_).
pose proof(YdZU(encoder_mark true)YxP Closed Yai en u enc YbDr Scan(proj1 Me)Name Visit Site)as<-.
destruct(Old(n2w 0)hp fp sp P O ltac:(change(0+8<=w2n hp);destruct O as(Low&_);unfold sourceBase in Low;lia))as(h&Q&Ord&_).
pose proof(proj1 Q)as Same;rewrite Heap in Same;injection Same as<-.
exact(Bound true u next Visit Heap(proj1(proj2 Ord))).
- destruct(Receipt u Visit)as(h&P0& (_&Hi) &_);unfold Yo in P0;rewrite Heap in P0;injection P0 as<-.
pose proof(Bound false u next Visit Heap Hi);lia.
Qed.
End Q6t.
Module QahJ.
Import QbJ Qaf Qc5.
Import extra.
Import Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QaX.
Import QaXK QOc QaXT QaXS Q7X QmS QrU ProtectedGlobal Qa2 QaO QQ.
Import QaC QbW Qat QaE Qaa Qafz QhW QQx.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Theorem YdZc {F}(s t:state 64 F)i:code s=Yh ->Ya s(strlit "i")(n2w i) ->evaluate(YdB,s)=(None,t) ->exists d z en last val ret,reached YdB s Ynh d/\
evaluate(Ynh,d)=(Some(panSem.Return val),z) /\memory d=memory s/\
reached YdB s Yai en/\Ya en(strlit "index")(n2w i) /\memory en=memory z/\
evaluate(Yai,en)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals t=globals last/\globals d=globals s.
Proof.
intros C Ix Run.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&D&Cont& ->).
assert(Fn:FLOOKUP Yh(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynh,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in*;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in*.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter&Sh&Rt).
assert(Rd:reached YdB s Ynh d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached YdB s YahY c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(YpV _ _ _ _ Cont)as(c0&Sk&Tail);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YpV _ _ _ _ Tail)as(mid&RunCall&End).
assert(Site:reached YdB s YJZ c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(YbE _ _ _ _ _ RunCall Logic.I)as(vals&p&binds&sh&ret&last&A&L&Body&_& ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold Ya in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as<-.
assert(Decl:FLOOKUP Yh(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yai,One)))by(vm_compute;reflexivity).
destruct(YdU9 c _ _ _ _ _ _ _ _(YP _ _ C _ _ Rc)Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tick:clock c<>0)by(exact(YkH _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:QJ.entry_call c(strlit "process_transaction")[loc "tx";loc "i"]Yai ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick)))end.
assert(At:reached YdB s Yai en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:Ya en(strlit "index")(n2w i))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YpV _ _ _ _ End)as(tmp&Sk&Inc);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YcY _ _ _ _ Inc)as(advance&_& ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.
Theorem YdZd {F}(s t:state 64 F)i:code s=Yh ->Ya s(strlit "i")(n2w i) ->evaluate(YdB,s)=(None,t) ->exists d z en last val ret,reached YdB s Ynh d/\
evaluate(Ynh,d)=(Some(panSem.Return val),z) /\memory d=memory s/\
reached YdB s Yai en/\Ya en(strlit "index")(n2w i) /\memory en=memory z/\
evaluate(Yai,en)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals t=globals last.
Proof.
intros C Index Run.
destruct(YdZc s t i C Index Run)as(d&z&en&last&val&ret&Fields).
exists d,z,en,last,val,ret;tauto.
Qed.
End QahJ.
Module QahK.
Import Qae QaE Qat.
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
Import QbW Qbf QdP Qdf QU Qa1 QN QT Qad Qc5.
Open Scope N_scope.
Import QWS QDX QJ QeV QSX Qah4 Q6t QaS Qaf QahJ Qmw Qaa Qam.
Theorem YdZe {F} root(start s t:state 64 F)ds js tx rc mark limit:block_transactions s t ds js ->code start=Yh ->(forall low,YaJ low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start Yek head ->Yam tx_guard head=true ->evaluate(YdB,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->i<limit ->YdZa next mark ->YNV head tx rc mark i ->YNV next tx rc mark(i+1)) ->forall i,i+N.of_nat(List.length ds)<=limit ->reached root start Yek s ->Ya s(strlit "i")(n2w i) ->YNV s tx rc mark i ->YNV t tx rc mark(i+N.of_nat(List.length ds)).
Proof.
intros Trace C End Step;revert End;induction Trace;intros End i Cap At Ix P.
- now rewrite N.add_0_r.
- pose proof(proj2(YbqV root start s u At H H0))as Next.
pose proof(YhO(strlit "i")YdB 1 eq_refl(dec_clock s)(n2w i)Ix)as Stride.
rewrite H0 in Stride;rewrite word_add_n2w in Stride.
cbn[List.length]in Cap;rewrite Nat2N.inj_succ in Cap.
assert(Room:YdZa u mark).
{ intros hp P0 Cap0.
assert(Floor:YaJ(w2n hp)(globals u))by(exists hp;repeat split;auto;lia).
pose proof(End _(YdYM _ _ _ _ _ Trace(YP _ _ C _ _ Next)Floor));lia. }
specialize(IHTrace End(i+1)ltac:(lia)Next Stride(Step _ _ _ At H H0 Ix ltac:(lia)Room P)).
cbn[List.length];rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat(List.length decoded)))with(i+1+N.of_nat(List.length decoded))by lia;exact IHTrace.
Qed.
Theorem YdZf {F} root(start s t:state 64 F)tx rc mark n:code start=Yh ->reached root start Yek s ->evaluate(Yek,s)=(None,t) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaJ low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start Yek head ->Yam tx_guard head=true ->evaluate(YdB,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->i<n ->YdZa next mark ->YNV head tx rc mark i ->YNV next tx rc mark(i+1)) ->YNV t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Step.
destruct(YaL YI Yek s)as(k&Work).
destruct(Yahf s t _ k(YP _ _ C _ _ At)Run Work)as(_&Full);destruct(Full eq_refl)as(ds&js&Trace&_).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(Ycqh _ _ _ _ _ _ Trace Ix Num)as H.
change(Yfa(n2w 0))with 9223372036854775808 in H.
unfold Yfa in H;rewrite w2n_n2w in H.
change(dimword 64)with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite(N.mod_small n)in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(YdZe root start s t ds js tx rc mark n Trace C End Step 0 ltac:(lia)At Ix)as FullPrefix.
rewrite<-Count;apply FullPrefix;split;intros j J;lia.
Qed.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:memory t=memory s ->YNV s tx rc h i ->YNV t tx rc h i.
Proof. unfold YNV,YoF;intros E;rewrite E;trivial. Qed.
Theorem YdZg {F} root(start s t:state 64 F)tx rc mark n:code start=Yh ->reached root start Yek s ->evaluate(Yek,s)=(None,t) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaJ low(globals t) ->low+32<=w2n mark) ->
(forall head d z v i,reached root start Yek head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdB(dec_clock head)Ynh d ->evaluate(Ynh,d)=(Some(panSem.Return v),z) ->YNV d tx rc mark i ->YNV z tx rc mark i) ->
(forall head en last ret i,reached root start Yek head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdB(dec_clock head)Yai en ->Ya en(strlit "index")(n2w i) ->evaluate(Yai,en)=(Some(panSem.Return ret),last) ->YdZa last mark ->YNV en tx rc mark i ->YNV last tx rc mark(i+1)) ->YNV t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Decode Process.
apply(YdZf root start s t tx rc mark n C At Run Ix Num Bound End).
intros head next i Site Active Iter Index Small Room P.
destruct(YdZd(dec_clock head)next i(YP _ _ C _ _ Site)Index Iter)as(d&z&en&last&val&ret&Rd&D&Md&Rp&Id&Me&Body&Mt&G).
assert(R:YdZa last mark)by(unfold YdZa,Yo in*;rewrite<-G;exact Room).
pose proof(Decode head d z val i Site Active Index Small Rd D(descriptor_memory_equal head d _ _ _ _ Md P))as After.
exact(descriptor_memory_equal last next _ _ _ _ Mt(Process head en last ret i Site Active Index Small Rp Id Body R(descriptor_memory_equal z en _ _ _ _ Me After))).
Qed.
End QahK.
Module QahL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qafq QmO Qb2 Qc1 QcG Qc4 Qeu Qax QJ Qae Qad QN QaS.
Open Scope N_scope.
Import QtI QaN QbW SiteTracker Qao Qagm QJy Qaw Qak Qbw.
Import Qaf.
Local Definition YdZh(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaG YdZh writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example root_writers:forallb(YaG(Yu0(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdZi {F}(last caller:state 64 F)site args mark low:code last=Yh ->YaJ low(globals last) ->lreach Yfu last site caller ->YN site(strlit "build_mpt_indexed")args ->Yo caller mark ->low+32<=w2n mark.
Proof.
intros C Floor P Here Mark.
destruct(Yyn(Yu0(strlit "txroot"))(strlit "build_mpt_indexed")Yfu Qafq.tx_root_allocation last caller site args eq_refl P Here)as(mid&Pre&Path).
pose proof(Yac _ _ _ _(YCJ _ _ _ _ _ Pre))as Visit.
destruct(Yph(Yu0(strlit "txroot"))Yfu last mid Qafq.tx_root_allocation low root_writers C eq_refl Floor Visit eq_refl)as(hp&H&Bound&Cap).
pose proof(YP _ _ C _ _ Visit)as Cm;rewrite(proj1 final_execution_builder_shapes)in Path.
destruct(YdTr mid caller "txroot" 32 _ site args hp Cm H Cap Path Here)as(u&Enter&Rest&_&_&Heap&Grow&Hi).
pose proof(Yc2 _ _ _ _ Cm Enter)as Cu.
assert(Seen:YdZh site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
lazymatch type of Rest with lreach ?q _ _ _=>destruct(Yph YdZh q u caller site(w2n(Yab hp(n2w 32)))outside_writers Cu eq_refl ltac:(exists(Yab hp(n2w 32));split;[exact Heap|lia]) (Yac _ _ _ _ Rest)Seen)as(actual&A&Fit&_)end.
unfold Yo in A;rewrite Mark in A;injection A as<-;change(w2n(n2w 32:word 64))with 32 in Grow;lia.
Qed.
End QahL.
Module QahM.
Import QaE Qat.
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
Import QbW Qbf QdP Qdf QU Qa1 QN QT Qad Qc5.
Open Scope N_scope.
Import QWS QDX QJ QeV QSX Qah3 Qmw Qaf Qaa Qam.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:memory t=memory s ->YNV s tx rc h i ->YNV t tx rc h i.
Proof. unfold YNV,YoF;intros E;rewrite E;trivial. Qed.
End QahM.
Module QahN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam Qafo Qafp QQx QY Qak QcX QdS QaP Qago Qagp Qagq QtI QaN QmO Qafq Qagr Qags Qagn QafJ Qah2 QJy QSX QahM Qmw QWS QaE Qat Qa1.
Lemma active_transaction_iteration {F}(s:state 64 F):Yam tx_guard s=true ->reached Yek s YdB(dec_clock s).
Proof.
intros Active;unfold Yam in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Lemma YdZj arr mark(top:word 64)i:w2n arr+16*i<=w2n top ->owned_below(Y7g arr mark i)top.
Proof.
intros Fit a(j&J& [->| ->]).
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt top);lia);lia.
- unfold YpY;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt top);lia);lia.
Qed.
Theorem YdZk input ctxt s0 k rows d z tx rc mark top i val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yjf rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yjf rows Ynh d ->w2n tx+16*i<=w2n top ->w2n rc+16*i<=w2n top ->evaluate(Ynh,d)=(Some(panSem.Return val),z) ->YNV d tx rc mark i ->YNV z tx rc mark i.
Proof.
intros D start Sites At Hp Cap Site Tx Rc Run[A B].
assert(Floor:YaJ(w2n top)(globals rows))by(exists top;split;[exact Hp|lia]).
assert(Keep:forall arr,w2n arr+16*i<=w2n top ->YoF d arr mark i ->YoF z arr mark i).
{ intros arr Room Before;apply(YdYI input ctxt s0 k Yjf rows d z(w2n top)(Y7g arr mark i)val D
ltac:(pose proof receipt_array_cuts;tauto)Sites At Floor Site(YdZj arr mark top i Room)Before Run). }
split;[exact(Keep tx Tx A)|exact(Keep rc Rc B)].
Qed.
End QahN.
Module QahO.
Import QahK QahL Q6t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam Qafo Qafp QQx QY Qak QcX QdS QaP Qago Qagp Qagq QtI QaN QmO Qafq Qagr Qags Qagn QafJ Qah2 QJy QSX QahM Qmw QWS QaE Qat Qa1 QahN Qagl Qagm Qd0 QoO.
Definition YdZl {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,reached QG.entry_call start YiU block ->lreach YiU block site caller ->YN site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start Yjf rows ->lreach Yjf rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yo rows top ->Yo caller mark ->w2n top<=w2n mark<=w2n Yz ->
(forall head en last ret i,reached Yjf rows Yek head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdB(dec_clock head)Yai en ->Ya en(strlit "index")(n2w i) ->evaluate(Yai,en)=(Some(panSem.Return ret),last) ->YdZa last mark ->YNV en tx rc mark i ->YNV last tx rc mark(i+1)) /\
(forall head last,reached Yjf rows Yek head ->Ya head(strlit "i")(n2w 0) ->evaluate(Yek,head)=(None,last) ->reached Yjf rows Yfu last ->lreach Yfu last site caller ->YNV last tx rc mark n ->YNV caller tx rc mark n).
Definition YdZm(args:list(exp 64)):=Some args=List.nth_error Y1m 0 \/Some args=List.nth_error Y1m 1.
Definition YdZn {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall en site caller key root arr n mark,reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->select_args[Var Local key;Var Local(strlit "ntx");Var Local root] ->YN site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->Yo caller mark ->w2n arr+16*n<=w2n mark ->YoF caller arr mark n.
Theorem YdZo select_args input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdZl select_args start ->YdZn select_args start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices Selected Here Arr Count Small Hp Fit.
set(args:=[Var Local key;Var Local(strlit "ntx");Var Local root])in*.
destruct(YdXP input ctxt s0 k block site caller args D Sites At Path Here)as(source&rows&tx&rc&n&top&Pub&Rows&Trail&Tx&Rc&N&_&_&Size&Left&Right&Cap&Heap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ Rows)as C.
assert(C0:code caller=Yh)by exact(Yc2 _ _ _ _ C Trail).
destruct(YdXd rows caller site args top C0 Trail Here Heap Cap)as(mark' &H&Bounds).
unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(Same:n=count).
{ unfold Ya in N,Count;rewrite Count in N;injection N as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
subst count.
destruct(Updates block rows site caller args tx rc mark top n At Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bounds)as(Process&Post).
destruct(Yyn YahZ(strlit "build_mpt_indexed")Yjf(Seq Yek Yfu)rows caller site args eq_refl Trail Here)as(head&Prefix&Rest).
pose proof(Yac _ _ _ _(YCJ _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial(seq_left_run Yek Yfu head))as Loop.
destruct(YdTs head caller Yek Yfu site args ltac:(change(~In args[]);auto)Rest Here)as(last&Run&_&Tail).
pose proof(Ycqm start head M(Yn _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:Ya head(strlit "ntx")(n2w n)).
{ unfold Ya in*;rewrite<-(YiR(strlit "ntx") (Seq Yek Yfu)head site caller eq_refl Rest);exact N. }
assert(Final:YNV last tx rc mark n).
{ apply(YdZg Yjf rows head last tx rc mark n C Loop Run Ix Num Size);[| |exact Process].
{ intros low Floor;apply(YdZi last caller site args mark low);try assumption.
rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YP _ _ C _ _ Loop). }
intros u d z val i Site Active Index Bound Body Eval Pair.
pose proof(Yn _ _ _ _ _ _ Site(active_transaction_iteration u Active))as R.
apply(YdZk input ctxt s0 k rows d z tx rc mark top i val D Sites Rows Heap Cap(Yn _ _ _ _ _ _ R Body));try assumption;lia. }
pose proof(reached_child _ _ _ _ _ _ Initial(seq_right_run _ _ _ _ Run))as After.
destruct(Post head last Loop Ix Run After Tail Final)as(A&B).
destruct Choices as[(-> &_)|(-> &_)];unfold Ya in*;[rewrite Tx in Arr|rewrite Rc in Arr];injection Arr as<-;assumption.
Qed.
Theorem YdZp input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdZl YdZm start ->YdXf start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices.
apply(YdZo YdZm input ctxt s0 k D Sites Updates
block site caller key root arr count mark At Path Choices).
destruct Choices as[(-> & ->)|(-> & ->)];[left|right];reflexivity.
Qed.
End QahO.
Module QahP.
Import Q6t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam Qafo Qafp QQx QY Qak QcX QdS QaP Qago Qagp Qagq QtI QaN QmO Qafq Qagr Qags Qagn QafJ Qah2 QJy QSX QahM Qmw QWS QaE Qat Qa1 QahN Qagl Qagm Qd0 QoO QahO QUx Qab.
Definition YdZq {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,reached QG.entry_call start YiU block ->lreach YiU block site caller ->YN site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start Yjf rows ->lreach Yjf rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yo rows top ->Yo caller mark ->w2n top<=w2n mark<=w2n Yz ->
(forall head en last ret i,reached Yjf rows Yek head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdB(dec_clock head)Yai en ->Ya en(strlit "index")(n2w i) ->evaluate(Yai,en)=(Some(panSem.Return ret),last) ->YdZa last mark ->YdZI en tx rc mark i/\YdZJ en tx rc mark i) /\
(forall head last,reached Yjf rows Yek head ->Ya head(strlit "i")(n2w 0) ->evaluate(Yek,head)=(None,last) ->reached Yjf rows Yfu last ->lreach Yfu last site caller ->YNV last tx rc mark n ->YNV caller tx rc mark n).
Definition YdZr {F}(start:state 64 F):=YdZq YdZm start.
Theorem YdZs {F} select_args(start:state 64 F):mapped start ->YdZq select_args start ->YdZl select_args start.
Proof.
intros M Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound.
destruct(Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound)as(Step&Post).
split;[|exact Post];intros head en last ret i H Active Index Small Body Ix Run Room Pair.
destruct(Step head en last ret i H Active Index Small Body Ix Run Room)as(Layout&Frame).
pose proof(Yn _ _ _ _ _ _ Rows H)as AtHead.
pose proof(Yn _ _ _ _ _ _ AtHead(active_transaction_iteration head Active))as AtIter.
exact(YdZK en last ret tx rc mark i(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ AtIter Body))Ix Layout Frame Pair Run).
Qed.
Theorem YdZt {F}(start:state 64 F):mapped start ->YdZr start ->YdZl YdZm start.
Proof. exact(YdZs YdZm start). Qed.
End QahP.
Module QahQ.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKk QaKu QbJ QaKw QaKv QGO QaKs QXs.
Theorem YdZu {F}(start:state 64 F):mapped start ->
(forall st ls rt,reached QG.entry_call start indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt ->YcFa(set_locals ls(dec_clock st))) ->YcHr start ->forall st,reached QG.entry_call start setter_body st ->YcFa st.
Proof.
intros M Indexed Witness st Site.
destruct setter_call_origins as(Decl&Parents).
destruct(Yf2 _ _ _ Decl Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&Seen&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];[|discriminate No].
lazymatch type of Seen with reached _ _ ?stmt _=>pose proof(Yc4 _ _ _ _ _(proj1 M)Seen(eq_refl:YcEG(strlit "mpt_set")stmt=true))as Member;pose proof(proj1(List.forallb_forall _ _) (proj1 all_setter_call_classes)stmt Member)as Class;apply Bool.orb_true_iff in Class as[Idx|Other]end.
- pose proof(Yc4 _ _ _ _ _(proj1 M)Seen Idx)as In;rewrite(proj2 all_setter_call_classes)in In.
destruct In as[Eq|[]];injection Eq as K Args;subst.
exact(Indexed u ls rt Seen Enter).
- lazymatch type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>destruct args as[|x[|a[|b[|c[|d rest]]]]];try discriminate Other;destruct x;try discriminate Other;destruct v;try discriminate Other;destruct rest;try discriminate Other;cbn[YcHq]in Other;apply Bool.orb_true_iff in Other as[Oh|Oh];apply bool_decide_spec in Oh;destruct(Witness kind m a b c d u ltac:(auto)Seen)as(h&H&Own);exact(YcHe u h _ a b c d ls rt(YP _ _(proj1 M)_ _ Seen)H Own Enter)end.
Qed.
End QahQ.
Module QahR.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QbJ QaOX QaKv QcE.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import Qds QaOl QaOk Q6q QaOm QaPD QaPB Qai.
Import QgD Qav Qaj Qae QaN QaTW QgL QaTe QaTX QfD QaSk QaRt Qzl Qdf QaTV QaKp QQ QaKw QafO QQx Qaf2 QaUG QZo QRR QaKu QaKt QaTg QO3 QaKq QeV.
Definition YdZv {F}(start s:state 64 F):Prop:=exists h arr n,Ya s(strlit "m")h/\YFn s h/\Ya s(strlit "slice_arr")arr/\Ya s(strlit "n")(n2w n) /\
n<=2^32/\w2n arr+16*n<=w2n h/\YoF s arr h n/\(0<n ->Y2p start arr).
Theorem YdZw input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall init,reached QG.entry_call start YcHb init ->YdZv start init) ->forall s,reached QG.entry_call start Yu4 s ->YdZv start s.
Proof.
intros D start Init s Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
remember(clock start-clock s)as fuel eqn:T;revert s Site T.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct indexed_loop_sites as((Dispatch&Parents) &Sites&Route).
destruct(Yf2 _ _ _ Dispatch Parents QG.entry_call start s Yu4(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M)At Marked)as In;rewrite Sites in In;destruct In as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeG _ _ _ _ _ _ Route(proj1 M)At)as(init&Hit&q&en& [= <-] &Decl&_& <-).
destruct(Init init Hit)as(h&arr&count&H&Tree&A&N&Cap&Room&Values&Key).
inversion Decl;subst;exists h,arr,count;split;[|split;[exact Tree|split;[|split;[|exact(conj Cap(conj Room(conj Values Key)))]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
- inversion Edge;subst.
assert(Run:evaluate(Yiu,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YEu Yiu eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaE _ _ _ _ At)as C.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(h&arr&count&H&Tree&A&N&Cap&Room&Values&Key).
assert(Row:reached QG.entry_call start Yiu(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
match goal with G:eval before _=Some(ValWord w),NZ:w<>n2w 0|- _=>destruct(lower_true before _ _ _ G NZ)as(ix&up&Ix&U&Lt)end.
change(FLOOKUP(locals before)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya before(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcHX start(dec_clock before)Yiu M B eq_refl Row)as(key&K&Kr&_).
destruct(YdSk input ctxt s0 k D(dec_clock before)s h arr count(w2n ix)Row H Tree A N Iw Lt Cap Room Values(ex_intro _ key(conj Kr(Key ltac:(lia)key K)))Run)as(Tu&Vu).
exists h,arr,count;split;[|split;[exact Tu|split;[|split;[|exact(conj Cap(conj Room(conj Vu Key)))]]]];unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybi key Yiu eq_refl _ _ _ Run Logic.I);assumption end.
Qed.
Theorem YdZx input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall init,reached QG.entry_call start YcHb init ->YdZv start init) ->forall st ls rt,reached QG.entry_call start indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt ->YcFa(set_locals ls(dec_clock st)).
Proof.
intros D start Init st ls rt Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeG _ _ _ _ _ _ index_encoder_path(proj1 M)Site)as(row&Row&Path).
destruct(Yko _ _ _ _ _ index_loop_parents(proj1 M)Row eq_refl)as(head&At&Edge).
destruct(YdZw input ctxt s0 k D Init head At)as(h&arr&n&H&Tree&_).
exact(YcHk start head row st h ls rt M(Yae _ _ _ D)At H(YcI5 head h(YcJl head h(structural_typed_handle head h Tree)))Edge Path Enter).
Qed.
End QahR.
Module QahS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaep Qaeq Qaes QaTV QaTT QgL QgD Qae Qad QcE QG SiteTracker QJ Qao Qaf QT QN QU Qav Qaj Qai Qac Qaem Qeq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yh ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yi guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yo3 s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QQx Qaf2 QPX QafI QafD QafE Qaet QdS Qc8 Qch QQ QafJ QaO6 QI3 Qbi QFi QdD Qaj QcE QgD QaT.
Local Abbreviation builder:=(Yi guestFn_build_mpt_indexed).
Theorem YdZy input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdSZ start ->forall entry,reached QG.entry_call start builder entry ->YdRq start entry.
Proof.
intros D start Sites Exec entry At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdRt start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdRu start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdSO input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdSY input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdRv start c xs ls(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
exists mark,arr,n;split;[exact Fields|split;[|exact Cap]].
intros Pos key K;destruct(Order Pos)as[Before|Bound];[|exact(Bound key K)].
destruct index_row_after_init_checks as(Closed&Init&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Yfc Yd4 YcVB YcVC builder=false)At)as(p&st&Mark&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVA input ctxt s0 k st builder entry D Reach Sub)as(actual&bs&Key&Bs&Earlier).
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord actual))in Key.
rewrite K in Key;injection Key as<-. destruct Table as(record&tab&B&_&_&First&Last&_).
rewrite Bs in B;injection B as<-;lia.
- rewrite Eq;exact(Exec u q c xs ls To Lex Here Enter A).
Qed.
End QahS.
Module QahT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaer QaRt QaUc QgL QgD Qae QaTW QaTV QaOm QRR QcE QaKr QaKq QdA Qrr Qfu Qam QG QJ Qeq Qaf Qaa Qao SiteTracker QU QT QN Qaj Qch Qav Qai Qan QQ QaO QaKt QBz Qad QM0 QaUb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QahR QahS QQx QafJ QaX Qbw QdD QaTg QeV QGO.
Local Abbreviation builder:=(Yi guestFn_build_mpt_indexed).
Local Example index_prefix:unique_route[binding_tail;binding_tail]YcHc builder YcHb.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdZz input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdSZ start ->forall init,reached QG.entry_call start YcHb init ->YdZv start init.
Proof.
intros D start Sites Exec init At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeG _ _ _ _ _ _ index_prefix(proj1 M)At)as(entry&Visit&q&en& [= <-] &Mark&p&u& [= <-] &New&_& <-).
destruct(YdZy input ctxt s0 k D Sites Exec entry Visit)as(mark&arr&n&Fields&Order&Fit).
pose proof Fields as(Hp&_);pose proof(YP _ _(proj1 M)_ _ Visit)as C.
pose proof(Yfi _ _ _ _ C Mark)as Code.
destruct(Yma _ _ _ _ _ _ _ _ _ _ index_prefix C Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(Yma _ _ _ _ _ _ _ _ _ _ installed_index_init Code New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yo3 st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFN inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of At with reached _ _ _ ?st=>set(u:=st)in*end.
destruct(YcHd start u M(Yae _ _ _ D)At)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals u)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory u a=memory entry a)by(intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia).
destruct(Ycg3 entry u mark arr n Fields Keys Old)as(Arr&N&V).
destruct Fields as(_&_&_&Small&Space&_).
exists mark,arr,n;split;[exact H|split;[|exact(conj Arr(conj N(conj Small(conj Space(conj V Order)))))]].
apply(Ycfk u mark(YcJk u mark Owned));exact(YcgA u mark Owned).
Qed.
End QahT.
Module QahU.
Import Base.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QahQ QahR QahT QafJ Qch QG Qaa QJ QGO QXs QaKs QQ Qav Qaj QN QT QqT QrF.
Local Opaque guestAst evaluate Yh.
Theorem Yda0 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdSZ start ->YcHr start ->forall st,reached QG.entry_call start setter_body st ->YcFa st.
Proof.
intros D start Sites Exec Witness st Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
exact(YdZu start M(YdZx input ctxt s0 k D(YdZz input ctxt s0 k D Sites Exec))Witness st Site).
Qed.
End QahU.
Module Qh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Local Opaque guestAst Yh evaluate.
Import Qx5 QET QxW Qaf QAE Qcv Qkr Qmn Qxw Q8s QaC QY.
Import alignment.
Import Parameters.
Import QN8 Qcw Qai Qc8 QbE QaJz QaKA.
Import QDm QL5 Qct QdM Qkf QnJ QaM Qja Qch Qaj Qav QqB.
Import SourceSemantics.
Import Qjc Qf9 Qby.
Definition Yda1 {F}(start:state 64 F):=forall lower,YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb5u s ->exists n,Yzn 1 s=Some n.
Lemma Yda2 {F}(s:state 64 F)n:Yzn 1 s=Some n ->Yne s.
Proof.
unfold Yzn,YcBX;intro H.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate H;destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate H.
cbn[read_frames]in H;destruct(bool_decide(Yaa(memory s)rec 16=n2w 0))eqn:K;try discriminate H.
apply bool_decide_spec in K;exists ev,rec;split;[exact E|split;[exact R|]].
unfold Yj;rewrite<-K;apply loaded_word.
Qed.
Import QAP.
End Qh4.
Module QahV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh Qcd QaS Qf4 ProtectedGlobal Qdk.
Import QaCo Qj1 QvU Qyv QaCp Qfl Qmd Qc4 Qdx QcG Qi3 Qcs Qax Qav QbI QyO Qab Qbj QfE QlQ QaHA QkK QaH9 Qnh Qbb Qac.
Lemma Yda3 {F}(s u:state 64 F)name n tail hp:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->reached(DecCall name One(strlit "alloc")[Const n]tail)s Ygs u ->exists d,reached tail d Ygs u/\memory d=memory s/\Ya d name hp/\
Yo d(Yab hp n) /\w2n hp+w2n n<=w2n(Yab hp n)<=w2n Yz/\code d=Yh.
Proof.
intros C Hp Hi Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?b ?st _ _=>exact(decoder_excluded b st u C(Yer _ _ Yc0o _ _ _ _ _ _ C En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&Lookup&_)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite C in Lookup.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew Lookup)as(m& [= <-] &Narg& ->).
lazymatch goal with B:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>destruct(YdU en fin n rv C Narg B)as(p&At&Room&Bound& -> &Mem&G);assert(Cf:code fin=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C))end.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as<-.
eexists;split;[exact More|split;[exact Mem|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split;[unfold Yo;cbn[globals set_var set_locals];rewrite G,FLOOKUP_UPDATE;reflexivity|auto]]]].
Qed.
Lemma Yda4 {F}(s u:state 64 F)name sh e tail:reached(Dec name sh e tail)s Ygs u ->exists d,reached tail d Ygs u/\Yl d=Yl s.
Proof.
intro Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst;eexists;split;[exact More|reflexivity].
Qed.
Lemma Yda5 {F}(s u:state 64 F):code s=Yh ->reached(Seq Ygs YnP)s Ygs u ->s=u.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- destruct(Ya2 _ _ _ _ More)as[(_& ->)|(q&z2&Edge2&Rest)];[reflexivity|];inversion Edge2;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of Rest with reached ?b ?st _ _=>exact(decoder_excluded b st u C(Yer _ _ Yc0o _ _ _ _ _ _ C En eq_refl)Rest)end end.
+exfalso;eapply decoder_excluded;[eapply YP;[exact C|eapply reached_child;[apply reached_root|exact Edge2]]|exact(eq_refl:excludes_site decode_mark Ymb Ya1Z=true)|exact Rest].
- exfalso;eapply decoder_excluded;[eapply YP;[exact C|eapply reached_child;[apply reached_root|exact Edge]]|exact(eq_refl:excludes_site decode_mark Ymb YnP=true)|exact More].
Qed.
Theorem Yda6 {F}(s u:state 64 F)addr:code s=Yh ->YaJ(w2n addr+8)(globals s) ->reached YC1 s Ygs u ->memory u addr=memory s addr/\YaJ(w2n addr+8)(globals u).
Proof.
intros C(hp&H&Low&Hi)Path.
destruct(Yda3 s u _ _ _ hp C H Hi Path)as(b&B&Mb&_&Hb&Lb&Cb).
destruct(Yda3 b u _ _ _ _ Cb Hb(proj2 Lb)B)as(d&D&Md&Z&Hd&Ld&CodeAtCall).
destruct Lb as(Rb&CapB);destruct Ld as(Rd&CapD);change(w2n hp+256<=w2n(Yab hp(n2w 256)))in Rb;change(w2n(Yab hp(n2w 256))+32<=w2n(Yab(Yab hp(n2w 256))(n2w 32)))in Rd.
change(reached(Seq Ya1l(Dec(strlit "si")One(Const(n2w 0))(Dec(strlit "err_code")One(Const(n2w 0))(Seq Ygs YnP))))d Ygs u)in D.
destruct(Ya2 _ _ _ _ D)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- exfalso;eapply decoder_excluded;[exact CodeAtCall|exact(eq_refl:excludes_site decode_mark Ymb Ya1l=true)|exact More].
- lazymatch goal with E:evaluate(Ya1l,d)=(None,?m) |- _=>destruct(YPC d m(Var Local(strlit "z32")) (Const(n2w 32))_ 32 CodeAtCall Z eq_refl ltac:(vm_compute;reflexivity)ltac:(eapply N.le_trans;[exact Rd|apply N.lt_le_incl,w2n_lt])E)as(_&Gz&Mem);assert(Cz:code m=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ E)CodeAtCall))end.
destruct(Yda4 _ _ _ _ _ _ More)as(x&X&Fx).
destruct(Yda4 _ _ _ _ _ _ X)as(y&Y&Fy).
assert(Cy:code y=Yh)by(exact(eq_trans(f_equal(@code 64 F)Fy)(eq_trans(f_equal(@code 64 F)Fx)Cz))).
destruct(Yda5 y u Cy Y).
pose proof(eq_trans(f_equal(@memory 64 F)Fy)(f_equal(@memory 64 F)Fx))as My.
pose proof(eq_trans(f_equal(@globals 64 F)Fy)(f_equal(@globals 64 F)Fx))as Gy.
change(memory y=memory z)in My;change(globals y=globals z)in Gy;split.
+rewrite My,Mem by(left;lia);rewrite Md,Mb;reflexivity.
+rewrite Gy,Gz;eexists;split;[exact Hd|lia].
Qed.
End QahV.
Module QahW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH9 QaFD QaFC QfE Qbj QaHA QahV.
Definition Yda7(p:prog 64):=forall F root(start s u:state 64 F),code start=Yh ->reached root start p s ->reached p s Ygs u ->reached root start(Seq Ygs YnP)u.
Lemma Yda8 a b:excludes_site decode_mark Ymb a=true ->Yda7 b ->Yda7(Seq a b).
Proof.
intros X B F root start s u C At Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(decoder_excluded _ _ _(YP _ _ C _ _ At)X T)|].
eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma Yda9 k sh e b:Yda7 b ->Yda7(Dec k sh e b).
Proof.
intros B F root start s u C At Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|].
inversion E;subst;eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdaA k sh args b:Yda7 b ->Yda7(DecCall k sh(strlit "alloc")args b).
Proof.
intros B F root start s u C At Path;pose proof(YP _ _ C _ _ At)as Cs.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|];inversion E;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of T with reached ?body ?en _ _=>exact(decoder_excluded body en u Cs(Yer _ _ Yc0o _ _ _ _ _ _ Cs En eq_refl)T)end end.
- eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdaB:Yda7(Seq Ygs YnP).
Proof. intros F root start s u C At Path;rewrite<-(Yda5 s u(YP _ _ C _ _ At)Path);exact At. Qed.
Lemma YdaC:Yda7(Yi guestFn_main).
Proof. repeat first[exact YdaB|apply Yda8;[reflexivity|]|apply YdaA|apply Yda9]. Qed.
Theorem YdaD {F}(start d c:state 64 F):code start=Yh ->reached QG.entry_call start Ygs d ->evaluate(Ygs,d)=(None,c) ->reached QG.entry_call start YnP c.
Proof.
intros C At Run;destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(R:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
eapply reached_child;[eapply YdaC;[exact C|exact R|exact Tail]|apply seq_right_run;exact Run].
Qed.
End QahW.
Module QahX.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf QfE Qan QU Qii QeL Qdg Qdm QeG Qc2 QeB QDz QqW.
Definition YuO(p:prog 64):=List.existsb(fun k=>YcRC k p)Yt8.
Lemma YRR {F} a b(s u:state 64 F)p:YuO p=true ->List.forallb(YaG YuO YGR)(functions guestAst)=true ->code s=Yh ->YuO(Seq a b)=false ->excludes_site YuO YGR a=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros Mark Early C Off Clean Path.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YdaE {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YuO p=true ->reached QG.entry_call start p u ->exists buf,FLOOKUP(globals u)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals u).
Proof.
intros M Base Mark Path.
assert(Early:List.forallb(YaG YuO YGR)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[rewrite<-Bad in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YRR Yf3 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YRR Ymr _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YRR YmX _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YRR mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YRR YCX _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbE _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcT3(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YjJ(Yky(w2n buf+64))u).
{ refine(Ynf YEQ e(w2n buf+64)Ce _ YuO ltac:(vm_compute;reflexivity)Marks Writes Floor p u T5 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End QahX.
Module QahY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB QqW QahX.
Example fork_sponge_checks:forallb(YaG YuO YJx)(functions guestAst)=true/\
forallb(YaG YuO writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdaF {F} a b(s dest:state 64 F)p:code s=Yh ->YuO(Seq a b)=false ->excludes_site YuO YJx a=true ->YuO p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 fork_sponge_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YdaG {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YuO p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YdaF Yf3 _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdaF Ymr _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdaF YmX _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Ynf YEk c(w2n YG)Cc _ YuO(proj2 fork_sponge_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QahY.
Module QahZ.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf QfE Qan QU Qii QeL Qdg Qdm QeG Qc2 QeB QDz QqW QahX QaKp QaKo.
Theorem YdaH {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YuO p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaJ(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaG YuO YGR)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YRR Yf3 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YRR Ymr _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YRR YmX _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YRR mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YRR YCX _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHU d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YuO ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QahZ.
Module Qaha.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import QahZ QgD.
Theorem YdaI {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall hdr,YxL start hdr ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuO(Seq(Yls key 24)(YcRD key))=true)by(unfold YuO;apply existsb_exists;exists key;auto).
destruct(YdaH start u _ M B Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yo in H;rewrite H in NH;injection NH as<-.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yar _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intro hdr;right;intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End Qaha.
Module Qahb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import Qii Qjg.
Definition YdaJ k:=keeps_key YaH Ys1(Seq(Yls k 24)(YcRD k)).
Example target_allocation_nibble_checks:forallb YdaJ Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdaK {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists ptr nib,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)YaH=Some(ValWord nib) /\aligned 3 ptr/\w2n nib+64<=w2n ptr/\w2n YG<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuO(Seq(Yls key 24)(YcRD key))=true)by(unfold YuO;apply existsb_exists;exists key;auto).
destruct(YdaE start u _ M B Chosen Reach)as(nib&Nib&nbase&NH&NLo&_).
destruct(YdaG start u _ M B Chosen Reach)as(sbase&SH&SLo&_).
unfold Yo in H;rewrite H in NH,SH;injection NH as<-;injection SH as<-.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,nib;rewrite Eq;split;[rewrite(Yar _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split].
- pose proof((proj1(forallb_forall _ _))target_allocation_nibble_checks key Member)as Q.
rewrite(Yar _ _(proj1 nibble_key_checked) (_,u) (proj1 Mu)Q _ _ Body);exact Nib.
- exact(conj Al(conj NLo SLo)).
Qed.
End Qahb.
Module Qahc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QU Qbf Qp3 Qag ProtectedGlobal QpV Qfy QqW QaRW Q8u QQw.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Lemma YdaL {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YAu u/\evaluate(YAu,u)=(Some(panSem.Return ret),v) /\
reached QG.entry_call start YC1 last/\Yl last=Yl v/\reached YC1 last sys s/\code last=Yh.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcz _ _ 13 Ypg main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRV 13 Ypg main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y5v YC1)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yh)by exact(YP _ _ C _ _ From).
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Closed Y5v _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y5v,x)=(None,_) |- _=>destruct(Yc5 x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yh(strlit "fork_init")=Some([],(YAu,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(reached_child _ _ _ _ _ _ From Edge)|split;[exact Frame|split;[exact Rest|exact(YP _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]]].
Qed.
End Qahc.
Module Qahd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QGs Qbi Qft QaHz QeC Qfy Qrh.
Definition YdaM(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->YHT p=true ->exists d c,reached root start Ygs d/\evaluate(Ygs,d)=(None,c) /\reached YnP c p u.
Lemma YdaN a b:YHT(Seq a b)=false ->excludes_site YHT YVp a=true ->YdaM b ->YdaM(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdaO k sh e b:YdaM b ->YdaM(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdaP k sh args b:YHT(DecCall k sh(strlit "alloc")args b)=false ->YdaM b ->YdaM(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _(proj1 header_excludes_system)_ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _(proj1 header_excludes_system)q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdaQ:YdaM(Seq Ygs YnP).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)Ygs _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem YdaR:YdaM YC1.
Proof. repeat first[exact YdaQ|apply YdaN;[reflexivity|reflexivity|]|apply YdaP;[reflexivity|]|apply YdaO]. Qed.
End Qahd.
Module Qahe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHf QaHe QaGk Qzy QaVa QaVZ.
End Qahe.
Module Qahf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGk QaH7.
Definition YdaS {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaJ(w2n scratch+64)(globals s).
Theorem YdaT {F}(s t:state 64 F)ret:mapped s ->YdaS s ->evaluate(Yi guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->YdaS t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc0Z(Seq(Yls(strlit "ssz_len_chunk")32)(Seq(Yls(strlit "ssz_offs")64)Yc0a)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc0Z,s))as[r a]eqn:Guard in E.
pose proof(Ydq _(YbV 2)Yc0Z eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YQ _ _ _ _ Guard M)as Ma;destruct(YaD(Yls(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(YaD(Yls(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c&Second&Tail).
destruct(Ysx a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
set(scratch:=Yab hp(n2w 32))in*;pose proof(YQ _ _ _ _ First Ma)as Mb.
destruct(Ysx b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2&Hi2&_&G2).
pose proof(YQ _ _ _ _ Second Mb)as Mc.
assert(Floor:YaJ(w2n scratch+64)(globals c))by(exists(Yab scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yar _ _ Yc0c(Yc0a,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(YpQ _(YsP _)YMp(YbJD _)Yc0a eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End Qahf.
Module Qahg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QaH7 QaH8 QfE Qdm QkK Qahf QdD QahX QaH9 Qcz Qii.
Theorem YdaU {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->YuO p=true ->reached QG.entry_call s p u ->YdaS u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaG YuO YGR)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YRR Yf3 _ entry u p Mark Early C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YRR Ymr _ a u p Mark Early Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YRR YmX _ b u p Mark Early Cb eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YRR Yc0g Yc0h c u p Mark Early Cc eq_refl eq_refl T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&Pre&Post&PostSafe&Ex&NoInit&Marks&Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yar _ _ Pre(YmX,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yar _ _ Pre(Ymr,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yar _ _ Pre(Yf3,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybwo entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:YdaS c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(64<=w2n hp<=w2n Yz);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbE _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "ssz_init")=Some([],(Yi guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YQ _ _ _ _ Sponge(YQ _ _ _ _ Sha(YQ _ _ _ _ Mem M)))).
destruct(YdaT(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yal _ _ Post Yc0h d p u Cz PostSafe T4));exact Sc|].
refine(Ynf Yc0h d(w2n scratch+64)Cz _ YuO ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc0h d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End Qahg.
Module Qahh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import Qahg QaH9.
Definition target_ssz_check k:=keeps_key(strlit "ssz_offs")Yc0k(Seq(Yls k 24)(YcRD k)).
Example target_ssz_checks:forallb target_ssz_check Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdaV {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord scratch) /\w2n scratch+64<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuO(Seq(Yls key 24)(YcRD key))=true)by(unfold YuO;apply existsb_exists;exists key;auto).
destruct(YdaU start u _ M B Zero Chosen Reach)as(scratch&Word&hs&NH&Bound&_).
unfold Yo in H;rewrite H in NH;injection NH as<-.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yar _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct workspace_path_checks as(_&_&ClosedSSZ&_).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yar _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End Qahh.
Module Qahi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaHD Qjj QaVW.
Definition YdaW input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,memory entry addr=cell/\reached QG.entry_call start Yc0y entry/\
evaluate(Yc0y,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\
Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo entry si/\
YaC0 entry base input 0(YzF input) /\
w2n scratch+32<=w2n base/\w2n base+YzF input+8<=w2n si/\w2n si<=w2n Yz/\YzF input<=134217712.
Theorem YdaX input(start s t:state 64 HostMemory)base scratch addr ret:mapped start ->reached QG.entry_call start YZE s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n addr+8<=w2n base ->w2n base<=w2n Yz ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YZE,s)=(Some(panSem.Return ret),t) ->YdaW input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Low Below Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YclW input base addr en z val C Hp Fit Below Al Oracle Host Dom Call)as Keep end.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaN0 input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Ybz3 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yh)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yh(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact Keep|];split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End Qahi.
Module Qahj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHE QaHF QaHD Qjj QQw Qahi QaVZ.
Theorem YdaY input(start s t:state 64 HostMemory)base scratch addr ret:mapped start ->reached QG.entry_call start(Yi guestFn_decode_host_input)s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yz ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yi guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->YdaW input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Gap Below Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaD Y8f YZE s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YZE a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
rewrite<-(Yclo s a scratch addr(proj1 Ms)Sc Gap Pre).
exact(YdaX input start a t base scratch addr ret M Ra ltac:(unfold Yo;rewrite(Yc0U s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0U s a _(proj1 Ms)Pre);exact Sc)ltac:(lia)Below Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YdaZ input(start s t:state 64 HostMemory)base scratch addr:mapped start ->reached QG.entry_call start Ygs s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yz ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Ygs,s)=(None,t) ->YdaW input start t base scratch addr(memory s addr).
Proof.
intros M Site Hp Sc Gap Below Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygs in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Ybqr L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(YdaY input start en u base scratch addr rv M At Hp Sc Gap Below Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7l Ya1Z);[reflexivity|exact E].
Qed.
Theorem Ydaa input ctxt s0 k s t base scratch addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs s ->evaluate(Ygs,s)=(None,t) ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->YdaW input(set_clock k s0)t base scratch addr(memory s addr).
Proof.
intros D At Run Hp Sc Gap Below;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Yc0w start s Ygs M Base eq_refl At)as(hp&Ptr&_&Fit&Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0v HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrC _ _ _ D))).
exact(YdaZ input start s t base scratch addr M At Hp Sc Gap Below Fit(Yc14 _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Yaj8 _ _ _ _ At)(Yalg guestAst _ s0 D))Run).
Qed.
End Qahj.
Module Qahk.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD Qjj Qjd Qak Qpb QaG.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHF Qaj QkK QrO QQw QaHE Qia QaHa QaHb QaJA QaL Qad Qab Qahi.
Definition Ydab input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in let np:=(base+n2w 18)%w in
exists b z n ret,memory b addr=cell/\reached QG.entry_call start Y34 b/\
evaluate(Y34,b)=(Some(panSem.Return ret),z) /\memory final=memory z/\
Ya b(strlit "np")np/\Ya b(strlit "nlen")n/\Ya b(strlit "si")si/\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo b pl/\
w2n np+w2n n<=w2n si/\w2n scratch+32<=w2n np/\w2n si+96<=w2n pl/\w2n pl<=w2n Yz/\
YaC0 b np input 18(w2n n).
Theorem Ydac input(start final:state 64 HostMemory)base scratch addr cell:mapped start ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->YdaW input start final base scratch addr cell ->YSG input=62/\Ydab input start final base scratch addr cell.
Proof.
intros M AddrLo AddrHi(en&last&ret&Incoming&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
set(n:=n2w(LENGTH input):word 64)in*;change(YzF input)with(w2n n)in*.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite<- (n2w_w2n n)at 1;apply Yq;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yc12 input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)as(First&outer&R1&E1&G1&P1&N1&Fit1&Cells1).
destruct(Yc2t start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc)ltac:(unfold Yo in*;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)as(alloc&done1&wit&R2&E2&M1&G2&P2&O&W&Fit2&Cells2).
destruct(Yc2v start alloc done1 scratch(base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yo in*;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)as(b&done2&R3&E3&M2&G3&SiRoom&Hi&Si&Np&Nlen&Min&Cells3).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yq;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaC0 b(base+n2w 18)%w input(Y35 input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yq;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j/\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j/\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(Yc2w input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[rewrite Cells3,Cells2,Cells1 by(try lia;intro Eq;apply(f_equal w2n)in Eq;rewrite ?Yq in Eq by lia;lia);exact Incoming|];split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yo;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf QfE Qan QU Qii QeL Qdg Qdm QeG Qc2 QeB QDz QqW QahX QaKp QaKo.
Theorem Ydad {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YuO p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaG YuO YGR)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YRR Yf3 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YRR Ymr _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YRR YmX _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YRR mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YRR YCX _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcEs d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YuO ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qahl.
Module Qahm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import Qahl QdD QgD.
Theorem Ydae {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuO(Seq(Yls key 24)(YcRD key))=true)by(unfold YuO;apply existsb_exists;exists key;auto).
destruct(Ydad start u _ M B Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yo in H;rewrite H in NH;injection NH as<-.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yar _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End Qahm.
Module Qahn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QU Qbf Qp3 Qag ProtectedGlobal QpV Qfy QqW QaRW Q8u QQw.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Import Qaha QgD QaS QaRX Qahb Qan Qcz QaKT.
Theorem Ydaf {F}(start s:state 64 F)key:mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->List.In key Yt8 ->exists p last nib, (forall hdr,YxL start hdr p) /\ FLOOKUP(globals last)YaH=Some(ValWord nib) /\ w2n nib+64<=w2n p/\ w2n YG<=w2n p/\ YaJ(w2n p+24)(globals last) /\ reached YC1 last sys s/\ FLOOKUP(globals s)key=Some(ValWord p) /\
forall q probe,reached QG.entry_call start q probe ->memory probe p=memory last p ->YQ0 probe p.
Proof.
intros M Base Site K;destruct(YcbP start s(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(YcbL start u v key ret K M Base At Run)as(p&hi&Ptr&Al&Fit&Bytes&Flag).
destruct(YdaK start u v key ret K M Base At Run)as(q&nib&Q&Nib&_&Lo&Sp).
rewrite Ptr in Q;injection Q as<-.
destruct(YcRG start u v key ret K M Base At Run)as(q&Q&_&Room).
rewrite Ptr in Q;injection Q as<-.
pose proof(f_equal(@globals 64 F)Frame:globals last=globals v)as G.
destruct(YdaI start u v key ret K M Base At Run)as(q&Q&Ordered).
rewrite Ptr in Q;injection Q as<-.
exists p,last,nib;split;[exact Ordered|];rewrite G;split;[exact Nib|split;[exact Lo|split;[exact Sp|split;[exact Room|]]]];split;[exact From|split].
{ destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals last=globals v);exact Ptr. }
intros q probe Visit Kept;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YcbM v probe p hi Al Fit(YP _ _(proj1 M)_ _ Visit));[| | |exact Bytes|exact Flag].
- rewrite D,(YbD _ _ _ _ At),(YbD _ _ _ _ Visit);reflexivity.
- rewrite B,(QQw.reached_byte_order _ _ _ _ At),(QQw.reached_byte_order _ _ _ _ Visit);reflexivity.
- rewrite Kept;exact(f_equal(fun z:state 64 F=>memory z p)Frame).
Qed.
Corollary Y4P {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists last nib, (forall hdr,YxL start hdr ptr) /\ FLOOKUP(globals last)YaH=Some(ValWord nib) /\ w2n nib+64<=w2n ptr/\ w2n YG<=w2n ptr/\ YaJ(w2n ptr+24)(globals last) /\ reached YC1 last sys s/\
forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory last ptr ->YQ0 probe ptr.
Proof.
intros M Base Site Target;destruct(YcRU start s ptr(proj1 M)Site Target)as(k&Member&Global).
destruct(Ydaf start s k M Base Site Member)as(p&last&nib&Ordered&Nib&Lo&Sp&Room&Path&Ptr&Read).
rewrite Global in Ptr;injection Ptr as<-;exists last,nib;auto 10.
Qed.
End Qahn.
Module Qaho.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QU Qbf Qp3 Qag ProtectedGlobal QpV Qfy QqW QaRW Q8u QQw.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Import Qaha QgD QaS QaRX Qahb Qan Qcz QaKT Qab Qaj Qahc Qahd QahV Qahe Qahh QaH8 QaH9 QkK QmV Qad.
Import SourceSemantics.
Import Qae Qahj Qahk QaJA QaHa QaHF QaJB QQw QaGd Qahm QdD Qahn.
Theorem Ydag {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->w2n YG<=w2n ptr/\(forall hdr,YxL start hdr ptr) /\
(forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr).
Proof.
intros M Base Site Target;destruct(Y4P start s ptr M Base Site Target)as(last&nib&Ordered&_&_&Sp&_).
split;[exact Sp|split;[exact Ordered|]].
destruct(YcRU start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdaL start s(proj1 M)Site)as(u&v&rv&post&At&Run&Visit&Frame&From&Cl).
destruct(Ydae start u v key rv K M Base At Run)as(q&Q&Order).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as<-;exact Order.
Qed.
End Qaho.
Module Qahp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QaH7 QaH8 QfE Qdm QkK QaH9 QaHh QdD QahX QaHi.
Theorem Ydah {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->YuO p=true ->reached QG.entry_call s p u ->Yc3L u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaG YuO YGR)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YRR Yf3 _ entry u p Mark Early C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YRR Ymr _ a u p Mark Early Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YRR YmX _ b u p Mark Early Cb eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YRR Yc0g Yc0h c u p Mark Early Cc eq_refl eq_refl T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&_&_&_&Ex&NoInit&Marks&Pure);destruct length_path_checks as(Pre&Post&PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yar _ _ Pre(YmX,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yar _ _ Pre(Ymr,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yar _ _ Pre(Yf3,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybwo entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc3L c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yz);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbE _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "ssz_init")=Some([],(Yi guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YQ _ _ _ _ Sponge(YQ _ _ _ _ Sha(YQ _ _ _ _ Mem M)))).
destruct(Yc3O(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yal _ _ Post Yc0h d p u Cz PostSafe T4));exact Sc|].
refine(Ynf Yc0h d(w2n scratch+32)Cz _ YuO ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc0h d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End Qahp.
Module Qahq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import Qahp QaHi QaH9.
Definition target_ssz_check k:=keeps_key(strlit "ssz_len_chunk")Yc0k(Seq(Yls k 24)(YcRD k)).
Example target_ssz_checks:forallb target_ssz_check Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydai {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuO(Seq(Yls key 24)(YcRD key))=true)by(unfold YuO;apply existsb_exists;exists key;auto).
destruct(Ydah start u _ M B Zero Chosen Reach)as(scratch&Word&hs&NH&Bound&_).
unfold Yo in H;rewrite H in NH;injection NH as<-.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yar _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct length_path_checks as(_&ClosedSSZ&_).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yar _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End Qahq.
Module Qahr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QU Qbf Qp3 Qag ProtectedGlobal QpV Qfy QqW QaRW Q8u QQw.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Import Qaha QgD QaS QaRX Qahb Qan Qcz QaKT Qab Qaj Qahc Qahd QahV Qahe Qahh QaH8 QaH9 QkK QmV Qad.
Import SourceSemantics.
Import Qahq QaHi QaHh Qae Qahj Qahk QaJA QaHa QaHF QaJB QQw QaGd.
Theorem Ydaj input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists d c base scratch,reached QG.entry_call start Ygs d/\evaluate(Ygs,d)=(None,c) /\
reached YnP c sys s/\Yo d base/\w2n scratch+64<=w2n ptr/\w2n ptr+8<=w2n base/\
(exists buf,FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) /\w2n buf+32<=w2n ptr) /\Ydab input start c base scratch ptr(memory d ptr) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory d ptr ->YQ0 probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YcRU start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdaL start s(proj1 M)Site)as(u&v&rv&last&At&Run&Visit&Frame&From&Cl).
pose proof(f_equal(@globals 64 _)Frame:globals last=globals v)as G.
pose proof(path_mapped _ _ _ _ M Visit)as Ml.
destruct(YdaR _ YC1 last last s sys Ml(reached_root _ _)From eq_refl)as(d&c&To&Dec&Rest).
pose proof(Yn _ _ _ _ _ _ Visit To)as Rd.
destruct(YcbL start u v key rv K M Base At Run)as(p&hi&Ptr&Al&Fit&Bytes&Flag).
assert(P:p=ptr).
{ destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),G,Ptr in Global;now injection Global. }
subst p;destruct(YcRG start u v key rv K M Base At Run)as(q&Q&_&Floor);rewrite Ptr in Q;injection Q as<-.
destruct(YdaV start u v key rv K M Base(Yc0f _ _ D)At Run)as(q&scratch&Q&S&Low);rewrite Ptr in Q;injection Q as<-.
assert(Fl:YaJ(w2n ptr+8)(globals last))by(rewrite G;destruct Floor as(hp&H&L&F);exists hp;split;[exact H|lia]).
destruct(Yda6 last d ptr Cl Fl To)as(Md&hp&Hp&Bnd&_).
destruct workspace_path_checks as(_&_&Closed&_).
assert(Sd:FLOOKUP(globals d)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite(proj2(Yal _ _ Closed YC1 last Ygs d Cl ltac:(vm_compute;reflexivity)To)),G;exact S).
pose proof(Ydaa input ctxt s0 k d c hp scratch ptr D Rd Dec Hp Sd ltac:(lia)Bnd)as WB.
destruct(Ydac input start c hp scratch ptr(memory d ptr)M ltac:(lia)Bnd WB)as(_&View).
destruct(Ydai start u v key rv K M Base(Yc3N _ _ D)At Run)as(q&buf&Q&Buf&Bounds);rewrite Ptr in Q;injection Q as<-.
destruct length_path_checks as(_&KeepBuf&_).
assert(Dbuf:FLOOKUP(globals d)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(proj2(Yal _ _ KeepBuf YC1 last Ygs d Cl ltac:(vm_compute;reflexivity)To)),G;exact Buf).
assert(Cbuf:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(Yar _ _ KeepBuf(Ygs,d) (proj1(path_mapped _ _ _ _ M Rd))eq_refl _ _ Dec);exact Dbuf).
exists d,c,hp,scratch;split;[exact Rd|split;[exact Dec|split;[exact Rest|split;[exact Hp|split;[exact Low|split;[exact Bnd|split;[exists buf;auto|split;[exact View|]]]]]]]].
intros q probe Reach Keep;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(YcbM v probe ptr hi Al Fit(YP _ _(proj1 M)_ _ Reach));[| | |exact Bytes|exact Flag].
- rewrite Dom,(YbD _ _ _ _ At),(YbD _ _ _ _ Reach);reflexivity.
- rewrite Endian,(QQw.reached_byte_order _ _ _ _ At),(QQw.reached_byte_order _ _ _ _ Reach);reflexivity.
- rewrite Keep,Md;exact(f_equal(fun z:state 64 _=>memory z ptr)Frame).
Qed.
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGO QaGP QYg QiO Qgy QaGQ.
Definition Ydak keys(p:prog 64):=forall F(s t:state 64 F)pl scratch addr,mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->YbyI s keys ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t addr=memory s addr.
Lemma payload_protects_upper keys off e:0<off<136 ->Ydak keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
eapply(Yr6 s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybe _ _ _ _ Pl));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->Ydak keys(panLang.Store(YbyK off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
destruct(YtR _ _ _ _ Put)as(v&V);destruct(Words k InK v V)as(w& ->).
assert(D:eval s(YbyK off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbyK;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(Yabs _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->Ydak keys p.
Proof. intros H F s t pl scratch addr M _ _ _ _ _ E;pose proof(Ydq _(YbV 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs addr)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaO.framed k x=true) ->Ydak keys x ->Ydak keys y ->Ydak keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch addr M P Sc Before Fit W E;destruct(Ya3 _ _ _ _ E)as(u&H&T).
destruct(X F s u pl scratch addr M P Sc Before Fit W H)as(G&Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybi k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbyI u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch addr(YQ _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt&M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->Ydak(k::keys)body ->Ydak keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch addr M P Sc Below Fit W E;destruct(YdV _ _ _ _ _ _ E)as(v&u&Ev&Body& ->).
destruct(Yxh s op args v Ev)as(w& ->).
assert(Wb:YbyI(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as<-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as<-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch addr M(Yat _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Theorem Ydal:Ydak[]YbyM.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|apply payload_protects_upper;lia|apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|apply payload_readonly;vm_compute;reflexivity].
Qed.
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGO QaGP QYg QiO Qgy QaGR.
Definition Ydam(p:prog 64):=forall F(s t:state 64 F)pl addr ret,mapped s ->Ya s(strlit "pl")pl ->w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Lemma payload_return_base:Ydam(panLang.Return(loc "pl")).
Proof. intros F s t pl addr ret M P Below Fit E;pose proof(Yt3 _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as<-;apply YLk in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl addr:mapped s ->Ya s(strlit "pl")pl ->w2n addr<=w2n pl ->0<off<136 ->w2n pl+136<dimword 64 ->evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl/\memory t addr=memory s addr.
Proof.
intros M P Below O Fit Put;split;[unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact P|].
apply(Yr6 s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybe _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->Ydam p ->Ydam(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl addr ret M P Below Fit E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&End).
destruct(payload_upper_step off e s u pl addr M P Below Off Fit Put)as(Pu&W).
destruct(Tail F u t pl addr ret(YQ _ _ _ _ Put M)Pu Below Fit End);split;congruence.
Qed.
Example installed_payload_upper:Ydam YbyP.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Lemma Ydan:Ydam YbyQ.
Proof.
intros F s t pl addr ret M P Below Fit E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&Rest);destruct(YcO _ _ _ _ _ _ Rest)as(v&Put2&Bind).
destruct(payload_upper_step 32 _ s u pl addr M P Below ltac:(lia)Fit Put)as(Pu&Wu);pose proof(YQ _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl addr Mu Pu Below ltac:(lia)Fit Put2)as(Pv&Wv);pose proof(YQ _ _ _ _ Put2 Mu)as Mv.
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yi guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbyH st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(YbyP,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YQ _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl addr ret Mb Pb Below Fit Tail)as(Eq&W).
split;[exact Eq|change(memory last addr=memory s addr);rewrite W;change(memory z addr=memory s addr);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End Qaht.
Module Qahu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO Qahs Qaht QaGS.
Theorem Ydao {F}(start s t:state 64 F)pl scratch hp addr ret:mapped start ->reached QG.entry_call start YbyD s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr<=w2n pl ->Yo s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yz ->evaluate(YbyD,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgK _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b&last&Path&R&Slots&Run).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(Ydal F s pre pl scratch addr Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G&W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yo b hp)by(unfold Yo;rewrite<-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ R Run)as(vs&pc&ls&rt&val&z&last2&Args&Look&Visit&Call&Rc&Body).
assert(Fn:FLOOKUP Yh(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Ybxe,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbyB start st z val hp M Mb Visit Hb ltac:(lia)Call addr ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pb]);destruct(Ydan F bound last2 pl addr ret(path_mapped _ _ _ _ M Rc)P ltac:(lia)Small Body)as(Out&End)end.
destruct(YrC _ _ _ _ _ Path _ _ Run)as(final&Run2&D);rewrite E in Run2;injection Run2 as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs2&pc2&ls2&rt2&v2&z2&last3&Args2&Look2&Call2&Body2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Mb),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Body in Body2;injection Body2 as<-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z addr=memory s addr);rewrite Keep;change(memory b addr=memory s addr);rewrite<-Mem;exact W].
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO QaVv QaVt Qjd QY QQw QaVs.
Import GasLimit.
Import Qahu.
Theorem Ydap {F}(start s t:state 64 F)raw pl scratch addr ret:mapped start ->reached QG.entry_call start(Yi guestFn_decode_payload)s ->Ya s(strlit "p")raw ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n pl ->w2n pl<=w2n Yz ->evaluate(Yi guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Proof.
intros M Site P Hp Sc Below Gap Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yi guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbxU tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD YbxU tail s t ret eq_refl E)as(a&Gate&Rest).
pose proof(Ydq _(Ytn 3)YbxU eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs&pc&ls&rt&val&z&end_&Args&Look&Visit&Alloc&Bound&Stores).
injection Args as<-;pose proof(YQ _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h&Ptr&Room&Lim& -> &Mem&G)end.
change(Yo a h)in Ptr;unfold Yo in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yab pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaS.
assert(Raw:Ya b(strlit "p")raw)by(apply Yat;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaO.Ybi(strlit "p")YbxU eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcO _ _ _ _ _ _ Stores)as(u&Put&End).
pose proof(Ybe b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbK b u _(loc "p")pl raw Dest Raw Put)as(_&Cell&Other).
destruct(Ybl _ _ _ _ Put)as(L&G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136)))=globals s|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start YbyD u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Su).
assert(Ru:Ya u(strlit "p")raw)by(unfold Ya;rewrite L;exact Raw).
assert(Old:memory u addr=memory s addr).
{ rewrite Other by(intro Eq;subst;lia);change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun m=>m addr)(f_equal fst Data:memory a=memory s)). }
destruct(Ydao start u end_ pl scratch(Yab pl(n2w 136))addr ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)ltac:(lia)ltac:(unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv&W).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(args2&body2&loc2&sh2&val2&end2&final&Args2&Look2&Call2&Tail2& ->).
injection Args2 as<-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yew in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as<- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as<-;split;[exact Rv|exact(eq_trans W Old)].
Qed.
End Qahv.
Module Qahw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaC QaN Qgy QaL Qc5 QaG Qbc QaO QiO Qak QaGR QaGj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaHc QaIQ QYg QaJ6 QaJ5 QaY Qay Qb4 QaIS QaGX Qg5 Qa00 QaGU QaGP QaJ7 QaIW QJ Qaa QaJ8 QaB Qbe QfI Qah QQ QaLC QaLG Qae Qad QaIx QYD Qk8 QaGS QG.
Import lemmas.
Import QaLH QaLI QeD.
Import QaLJ QaLK QaGZ QH2 QaGv Qab Qa2 Qag ProtectedGlobal.
Import GasLimit.
Import QaLL QaVw QaGn QaGt QaGv Qjd QY Qahv.
Theorem Ydaq {F}(start s t:state 64 F)si pl scratch raw n addr ret:mapped start ->reached QG.entry_call start YWF s ->Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yz ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Ybyj=Some[ValWord raw;ValWord n] ->evaluate(YWF,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Site Si H Sc Low Old Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcIv _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(YcIt pl)+32=w2n pl)by(apply YcIu;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Ydap start entry z raw pl scratch addr val M Visit eq_refl H Sc ltac:(lia)ltac:(lia)Hi Call)as(_&Written).
destruct(YcIr start entry z pl(YcIt pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc
ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybe inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbK inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_&W&Rest).
destruct(Ybl _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbI(strlit "ssz_offs")_(Ybx(strlit "ssz_offs")6)YcIm eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Ybyl u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Frame:memory last addr=memory u addr).
{ apply(Ybzw F start u last si addr scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|left;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last addr=memory s addr);rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End Qahw.
Module Qahx.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD Qjj Qjd Qak Qpb QaG.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHF Qaj QkK QrO QQw QaHE Qia QaHa QaHb QaJA QaL Qad QaJB QaVr QaGZ QaN QaGL Qak Qcf QaGb Qgy QaHC Qaf Qa4 Qab.
Local Opaque guestAst evaluate_decls.
Import QaVx QaYj QaYh Qahw Qahk.
Theorem Ydar input start final base scratch addr cell:mapped start ->Ydab input start final base scratch addr cell ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yz ->memory final addr=cell.
Proof.
intros M(s&t&len&ret&Incoming&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)Low Old BaseHi.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yab si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Y9F _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yxh _ _ _ _ V0)as(lo& ->).
destruct(Y9F _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yxh _ _ _ _ V1)as(vh& ->).
destruct(Y9F _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yxh _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(YcmM start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(YgK _ _ _ _ Ybyt _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&_).
destruct(Ybys b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Ybyj=Some[ValWord raw;ValWord n]).
{ cbn[Ybyj extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yo c pl)by(unfold Yo;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yq;change(w2n Yz)with 2952790016 in BaseHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Ydaq start c t2 si pl scratch raw n addr ret M Rc Sic Hc ScC Low ltac:(lia)Sep Cap Size Args Ec)as W.
rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2),W,Keep by lia;exact Incoming.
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
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QU Qbf Qp3 Qag ProtectedGlobal QpV Qfy QqW QaRW Q8u QQw.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Import Qaha QgD QaS QaRX Qahb Qan Qcz QaKT Qab Qaj Qahc Qahd QahV Qahe Qahh QaH8 QaH9 QkK QmV Qad.
Import SourceSemantics.
Import Qae Qahj Qahk QaJA QaHa QaHF QaJB QQw QaGd Qahr Qahx QaHB.
Theorem Ydas input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists d c base scratch,Yo d base/\w2n ptr+8<=w2n base/\FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr/\reached QG.entry_call start Ygs d/\evaluate(Ygs,d)=(None,c) /\reached YnP c sys s/\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory c ptr ->YQ0 probe ptr).
Proof.
intros D start Site Target.
destruct(Ydaj input ctxt s0 k s ptr D Site Target)as(d&c&hp&scratch&Rd&Dec&Rest&H&Low&Before& (buf&Buf&Bound) &View&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Yc0w start d Ygs M(Yae _ _ _ D)eq_refl Rd)as(h&Ptr&_&Fit&_).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Ydar input start c hp scratch ptr(memory d ptr)M View ltac:(lia)Before Fit)as Frame.
exists d,c,hp,buf;split;[exact H|split;[exact Before|split;[exact Buf|split;[exact Bound|]]]];split;[exact Rd|split;[exact Dec|split;[exact Rest|]]];intros q probe At Word;apply(Test q probe At);exact(eq_trans Word Frame).
Qed.
End Qahy.
Module Qahz.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaHR Qsw Qdf QaHS QaC Qah QaHT QaHH QaHI QaVj QZ QaS Qan Qkc Qag Qcd.
Local Opaque guestAst evaluate functions.
Import QaVk Qjg QaVl Qbi QaNI QaVm.
Theorem Ydat {F}(s u:state 64 F)p si pl high st pad out:mapped s ->YsD s high st pad out ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->reached QaHH.attempt_validation s p u ->Yd4 p=true ->exists v,reached QaHI.headers_after v p u/\mapped v/\YsD v high st pad out/\
Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M((hp&fp&sp&P&O) & (other&Ptr&Floor&Cap) &St&Pad&Out)Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YcmJ s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaK en hp fp sp)by(unfold YaK;rewrite G;exact P).
pose proof(fun a L R Top=>YcmH en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YQ _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
split;[etransitivity;[exact(Yar _ _ Ts(_,en) (proj1 Me)Ks _ _ Run)|cbn[snd];rewrite G;exact St]|].
split;[etransitivity;[exact(Yar _ _ Tp(_,en) (proj1 Me)Kp _ _ Run)|cbn[snd];rewrite G;exact Pad]|].
etransitivity;[exact(Yar _ _(proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me)eq_refl _ _ Run)|cbn[snd];rewrite G;exact Out]. }
split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
intros a Lst Lpad High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qahz.
Module Qai0.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QaEk QaHX QaHY QoP QJl QcT QDv QaN9 QaNA QY QRm QcX QJ Qa0B QaNB.
Import alignment.
Import QaNG Qad Qae QaEe QaNH Qa3K QbH Qau Qf4 QlD QaS Qdk Qa2 QcL QaNI QaNJ QGs Qft Qbj Qax Qbi QaVD Qgb.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:code s=Yh ->Yd4 p=true ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q(set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(pc&b&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yer _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Import QaW5.
Theorem Ydau {F}(s u:state 64 F)si n m low high st pad out p:mapped s ->YsD s high st pad out ->Ya s(strlit "si")si ->Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->low<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcQG(strlit "nodedb"))s p u ->Yd4 p=true ->exists z,reached YcQU z p u/\mapped z/\YsD z high st pad out/\
(forall a,low<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Bound Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Mark Path)as(pc&ls&rt&ret&t&Site&Run&Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcQT s t si 40 n low high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Mark Rest)as(q&ls2&rt2&rv&last&Call&End&Tail).
destruct(YcQT b last si 56 m low high st pad out(strlit "codedb")q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)as(Mz&Wz&Kept&Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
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
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaYk QhQ QaVh QjC.
Theorem Ydav input ctxt s0 k d c p u addr base buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygs d ->evaluate(Ygs,d)=(None,c) ->reached YnP c p u ->Yd4 p=true ->Yo d base ->w2n addr+8<=w2n base ->FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) ->w2n buf+32<=w2n addr ->
(forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n addr) ->exists si pl fin key b,memory b addr=memory c addr/\w2n addr+16<=w2n si/\YhA start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycxp(memory b)pl/\Y9G b pl fin/\Y8 b/\Yb5 b Yc9 Yc8 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n addr) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark Hbase AddrHi Buf AddrLo Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjp input ctxt s0 k d c D At Dec)as(base0&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
unfold Yo in Hbase,Hp;rewrite Hbase in Hp;injection Hp as<-.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciI input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
pose proof Hbase as Hp;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjw c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciL h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3K input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Ycib start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc36 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAH si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(YckC _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
rewrite Buf in Sc;injection Sc as<-.
exists si,pl,fin,key,b;split;[rewrite MemB,Saved by lia;reflexivity|split;[lia|]];split.
{ intros ws Hw;destruct(YcmF start d Ygs M Base(YGW _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yo in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycxr input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycxs(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YcjX c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaK in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEv start d Ygs M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(Ygs,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yal _ _(proj1 mpt_scratch_checks)YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|exact(Order out Init)].
+destruct(Ycip input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycip input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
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
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaVi QaVm QaVl QaW4 QaW5 QaW6 QfC Qa7 QaNI QaYk QhQ QaYl Qaa QahW Qaho Qahy QeL Qfy QaT Qahz Qai0 Qai1 Q8u QgD.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Example decoded_path_to_initialized_tail:Yfc Yd4 YHT YM8 YnP=true/\YeY Yd4 YnP=[Yeo].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydaw input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists u si pl(fin bs:word 64),reached QG.entry_call start Yeo u/\reached Yeo u sys s/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\
memory u si=Word pl/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\
YaJ(w2n fin)(globals u) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ w2n fin<=w2n bs/\(forall hdr,YxL start hdr ptr) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory u ptr ->YQ0 probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ydag start s ptr M(Qav.Yae _ _ _ D)Site Target)as(Sp&Ordered&HashOrder).
destruct(Ydas input ctxt s0 k s ptr D Site Target)as(d&c&base&buf&Hp&Before&Buf&Below&At&Run&AfterDecode&Test).
pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mc.
destruct system_entry_after_state_init as(Closed&_&Bad).
destruct decoded_path_to_initialized_tail as(Safe&Unique).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 Mc)Safe Bad AfterDecode)as(q&u&Mk&Suffix&From).
pose proof(Yc4 Yd4 YnP c u q(proj1 Mc)Suffix Mk)as Member;rewrite Unique in Member;destruct Member as[<-|[]].
destruct(Ydav input ctxt s0 k d c _ u ptr base buf D At Run Suffix Mk Hp Before Buf Below HashOrder)as(si&pl&fin&key&b&Old&PtrSi&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ydat v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a ltac:(lia)ltac:(lia)B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Ydau db u si n m(w2n ptr)_ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycxv z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycmy z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmz last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by(assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia);rewrite Kz by lia;apply Slots;lia. }
pose proof(YdaD start d c(proj1 M)At Run)as Rc.
exists u,si,pl,fin,bs;split;[exact(Yn _ _ _ _ _ _ Rc Suffix)|];split;[exact From|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]]]].
split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact Size|split;[exact Fl|split;[exact Bstate|split;[exact Bfloor|split;[exact Ordered|]]]]]]]].
intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq,Keep by lia;exact Old.
Qed.
End Qai2.
Module Qai3.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaX4 QaV6 QaX6 Qfj Qa7 QaX5 QhQ QdD QaYk QaYm Qai2 Q8u.
Theorem Ydax input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists h hdr si pl key bs arr n,w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\(forall hdr,YxL start hdr ptr) /\(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory h ptr ->YQ0 probe ptr) /\reached QG.entry_call start YxO h/\
reached YxO h(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo h hdr/\w2n hdr<=w2n Yz/\YcA h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\
w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Ycxp(memory h)pl/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoF h arr hdr n.
Proof.
intros D start Root Target;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ydaw input ctxt s0 k sys ptr D Root Target)as(st&si0&pl0&cap0&bs0&Reach&From&Si0&Pl0&_&Sp&PtrSi&_&_&_&_&_&Ordered&Test).
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycpx input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycxw input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycq9 st sys pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
unfold Ya in Si0;rewrite Si in Si0;injection Si0 as<-.
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Sp|split;[exact PtrSi|split;[exact Ordered|split;[intros q probe At Eq;apply(Test q probe At);now rewrite Eq,Mem|]]]];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqk st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yo in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycq5 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qai3.
Module Qai4.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhQ QaYn QaZ0 QaYk QaYo QaZ1 QfA Qaz Qai3 Q8u.
Theorem Yday input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ydax input ctxt s0 k sys ptr D Root Target)as(h&hp&si&pl&key&bs&arr&n&Sp&PtrSi&Ordered&Test&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(YcyR input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yo in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yi guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaU _ _(proj1 header_excludes_system)Yf6(set_locals ls(dec_clock h)) (Yi guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Yf6,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(At:reached QG.entry_call start Yf6 entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
destruct(memory h ptr)as[first]eqn:A;destruct(memory h(ptr+n2w 8)%w)as[second]eqn:B.
pose proof(proj1(YcyO input ctxt s0 k entry fin hp si pl arr n ret lower ptr first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])Sp ltac:(lia) (Ordered hp)Prior Saved Run ltac:(lia)))as Held.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)).
exists out,si,pl,bs,hp;split;[exact(YcqT entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|split;[exact(YcqS input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|]];split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[|]]]]]]].
+change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yar _ _(proj1 block_pointer_after_init)(Yf6,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs.
+intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq;exact Held.
Qed.
End Qai4.
Module Qai5.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QaZ2 QhQ QaYk Qai4 Q8u.
Theorem Ydaz input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),Y8 out/\YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start Yna out/\reached Yna out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yday input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(out&si&pl&bs&hdr&Floor&Tab&At&End&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip Yp5)out(Yi guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Ycq7 panLang.Skip Yp5 out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YcsZ start out sys hdr lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(Ycsc start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yal _ _(proj1 block_pointer_after_init)Yna last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,si,pl,bs,hdr;split;[exact Al|];split;[exact Fl|split;[exact Tl|split;[exact Reach|split;[exact Tail|]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bend|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kl,Kv;try reflexivity;lia.
Qed.
End Qai5.
Module Qai6.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD QGO Qan Qcd QfE QCh Qld Qqp QaKo QaTp QaH9 QaVB QjC QdK QaVg Qa7 QahX QqW.
Definition Ydb0(f:funname):=bool_decide(f=strlit "u256_ws_init") ||YGR f.
Example workspace_excludes_system_target:List.forallb(YaG YuO Ydb0)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydb1 {F} b(s u:state 64 F)p:code s=Yh ->YuO p=true ->reached(Seq Ybea b)s p u ->exists t,evaluate(Ybea,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _ workspace_excludes_system_target Ybea _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem Ydb2 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->YuO p=true ->reached QG.entry_call start p u ->exists ws,Yo(YcC start)ws/\FLOOKUP(globals u)Yhy=Some(ValWord ws) /\YaJ(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;assert(Early:List.forallb(YaG YuO YGR)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YRR Yf3 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YRR Ymr _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YRR YmX _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YRR mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YRR YCX _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
pose proof(YQ _ _ _ _ Mpt Md)as Me.
change(reached(Seq Ybea after_workspace)e p u)in T5.
destruct(Ydb1 _ e u p(proj1 Me)Mark T5)as(f&Init&T6).
assert(Before:evaluate(YY4,a)=(None,e))by(unfold YY4;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(Ybee _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhy=Some(ValWord(n2w 0))).
{ rewrite(Ybef YY4 _ _(proj1 Ma)eq_refl Before),(Ybef Yf3 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybec e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(YQ _ _ _ _ Init Me)as Mf.
refine(Ynf after_workspace f(w2n ws+640)(proj1 Mf)_ YuO ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yab ws(n2w 640));auto)p u T6 Mark).
intros z y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct z;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import QdK Qai6 QdD QgD.
Theorem Ydb3 {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,Yo(YcC start)out ->w2n out+640<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuO(Seq(Yls key 24)(YcRD key))=true)by(unfold YuO;apply existsb_exists;exists key;auto).
destruct(Ydb2 start u _ M B Zero Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yo in H;rewrite H in NH;injection NH as<-.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yar _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;unfold Yo in Installed,Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End Qai7.
Module Qai8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QU Qbf Qp3 Qag ProtectedGlobal QpV Qfy QqW QaRW Q8u QQw.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Import Qaha QgD QaS QaRX Qahb Qan Qcz QaKT Qab Qaj Qahc Qahd QahV Qahe Qahh QaH8 QaH9 QkK QmV Qad.
Import SourceSemantics.
Import Qae Qahj Qahk QaJA QaHa QaHF QaJB QQw QaGd Qai7 QdK QdD Qahn.
Theorem Ydb4 {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->
(forall out,Yo(YcC start)out ->w2n out+640<=w2n ptr).
Proof.
intros M Base Zero Site Target;destruct(YcRU start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdaL start s(proj1 M)Site)as(u&v&rv&post&At&Run&Visit&Frame&From&Cl).
destruct(Ydb3 start u v key rv K M Base Zero At Run)as(q&Q&Order).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as<-;exact Order.
Qed.
End Qai8.
Module Qai9.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK Qay QjC QaZ3 QaZ4 QaXy QhQ QfA Qaz Qai5 Qai8 Q8u.
Theorem Ydb5 input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start Yow out/\reached Yow out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ydaz input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (hp&fp&sp&P&O) & (floor&Heap&Low&High) &T&Visit&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&B&Test).
rewrite(proj1 P)in Heap;injection Heap as<-.
pose proof(Ydb4 start sys ptr M(Yae _ _ _ D) (YGW _ _ D)Root Target)as Digit.
destruct(YcyX start s Yna M(Yae _ _ _ D) (YGW _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsp start s M(Yae _ _ _ D)Visit)as Sc.
change(reached(Seq YJ2 Yow)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YJ2 _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJ2,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yh(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxn,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxn en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Normal)]]. }
assert(Writes:Ycsk en ws)by(exact(Ycum start en ws M At W)).
destruct(Ycsl en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(Ycsm en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),si,pl,bs,hdr;split;[exact Floor|split;[exact Tout|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
split;[exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split]]]]]].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yar _ _(proj1 block_pointer_after_init)(Yxn,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qai9.
Module QaiA.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qau Qag Qdk QnP Qf4 QcX QaZ3 QaZ5 Qfj QfA Qaz Qai9 Q8u.
Theorem Ydb6 input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start Yzb out/\reached Yzb out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ydb5 input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (floor&Ptr&Low&High) &Table&Site&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuq start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycuo _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdJ _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2J)Yow s Yzb t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2J(YkG "execute_block")Yaul Yzb)by(exact(proj2(proj2 U))).
rewrite(Ymc _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yar _ _(proj1 block_pointer_after_init) (before_mark(YkG "execute_block")Yow,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr5 s last hp fp sp Ms P O Run);lia).
exists t,si,pl,bs,hdr;split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpQ _(YsP _)_(YbJE _) (before_mark(YkG "execute_block")Yow)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqk s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[rewrite Gbs;exact Bs|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QaiA.
Module QaiB.
Import QaV Qac Qbc Qc5 Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaZ6 QaZ3 QcX QdS QaC QaY QaYk QeR QbT QaX5 Qg4 QaN QY.
Import extra.
Import QaiA Q8u.
Theorem Ydb7 input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start Yas out/\reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys/\
w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ydb6 input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr&Floor&T&Visit&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yoc Yauo)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start YiU entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(p1&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p2&u2&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?out _ _=>exists out,si,pl,bs,hdr end;split;[exact Floor|split;[exact T|split;[eapply reached_child;[eapply reached_child;[exact At|exact E1]|exact E2]|split;[exact R2|]]]].
split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bs|exact Test]]]]]].
- pose proof(YaU _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfi _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaiB.
Module QaiC.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY0 QaY1 QbT Qht QMC Qcw Qai QyB Qkp Qpw QjL QaZ7 QaZ8 QeR QQJ Qdr Qa5n QCG QZ Qad QaXH QaH.
Import alignment.
Import QhR.
Import QfA Qaz QaiB Q8u.
Theorem Ydb8 input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t(hdr bo hp fp sp bs:word 64),reached QG.entry_call start Ysj t/\reached Ysj t(Yi guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaK t hp fp sp/\Ybz hp fp sp/\YcA t hdr/\w2n ptr+16<=w2n bs/\w2n bs<=w2n hdr/\w2n YG<=w2n ptr/\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory t ptr ->YQ0 probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(Ydb7 input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)as(s&si&pl&bs&hdr&Floor&T&At&R2&Front&PtrSi&Gap&PlHi&Below&Bs&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtE(Seq Yp7 Ysj))s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtE _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yp7 _ _ sys(Yfi _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtE,_)=(None,_),B:evaluate(Yp7,_)=(None,_) |- _=>destruct(Ycv5 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);destruct(Ycyj _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
eexists t,hdr,bo,_,fp,sp,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|].
split;[exact R4|split;[exact Bo|split;[exact Low|split;[exact Room|split;[exact Pa|split;[exact Oa|split;[exact Tab|split;[lia|split;[exact Below|split;[exact Front|]]]]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QaiC.
Module QJz.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT Qbw.
Section UniqueExecution.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Hypothesis closed:forallb(YaG mark outside)(functions guestAst)=true.
Context {F:Type}.
Inductive focused(p:prog 64)(s:state 64 F):prog 64->state 64 F->Prop:=
|focus_here:focused p s p s|focus_next q t r u:mark p=false ->YdYm mark outside p=true ->child_run p s q t ->off q=false ->focused q t r u ->focused p s r u.
Lemma Ydb9 p s a x q t:focused p s a x ->mark a=false ->YdYm mark outside a=true ->child_run a x q t ->off q=false ->focused p s q t.
Proof. intro Path;induction Path;intros;[eapply focus_next;eauto;constructor|eapply focus_next;eauto]. Qed.
Lemma YTU root start p s:code start=Yh ->
(forall q u,reached root start q u ->separated mark outside q=true) ->reached root start p s ->off p=false ->focused root start p s.
Proof.
intros C Check At;induction At as[|a x q t Before IH Edge];intros Live;[constructor|].
pose proof(YP _ _ C _ _ Before)as Cx.
assert(P:off a=false)by(destruct(off a)eqn:A;[assert(Dead:off q=true)by(exact(YDu mark outside closed _ _ _ _ Cx Edge A));congruence|reflexivity]).
pose proof(Check _ _ Before)as Safe;unfold separated in Safe;destruct(mark a)eqn:Mark.
- assert(Dead:off q=true)by(exact(YdYn mark outside closed _ _ _ _ Cx Safe Edge));congruence.
- exact(Ydb9 _ _ _ _ _ _(IH P)Mark Safe Edge Live).
Qed.
Lemma YdbA p s q t:focused p s q t ->mark q=true ->code s=Yh ->forall r u,focused p s r u ->mark r=true ->q=r/\t=u.
Proof.
intro A;induction A as[p s|p s a x q t M Choice Edge Live More IH];intros End C r u B Other;inversion B;subst;try solve[congruence|auto].
match goal with E:child_run p s ?b ?y,L:off ?b=false|- _=>destruct(YdYp mark outside closed p s a x b y C Choice Edge E Live L)as[Eq St];subst end.
eapply IH;[exact End|exact(Yfi _ _ _ _ C Edge)|eassumption|exact Other].
Qed.
Theorem YdbB root(start:state 64 F)p s t:code start=Yh ->YeY(fun a=>negb(separated mark outside a))root=[] ->mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros C Static Mark A B.
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(separated mark outside a)eqn:Q;[reflexivity|].
assert(Bad:negb(separated mark outside a)=true)by(now rewrite Q).
pose proof(Yc4(fun z=>negb(separated mark outside z))_ _ _ _ C V Bad)as In;rewrite Static in In;contradiction. }
assert(Live:off p=false)by(destruct p;cbn[off excludes_site];rewrite Mark;reflexivity).
exact(proj2(YdbA _ _ _ _(YTU _ _ _ _ C All A Live)Mark C _ _(YTU _ _ _ _ C All B Live)Mark)).
Qed.
End UniqueExecution.
End QJz.
Module Qlg.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt.
Theorem YfH {F}(start s t:state 64 F):code start=Yh ->reached QG.entry_call start YaV s ->reached QG.entry_call start YaV t ->s=t.
Proof. intros C A B;destruct beacon_unique_check as[Closed Static];exact(YdbB _ _ Closed QG.entry_call start YaV s t C Static eq_refl A B). Qed.
End Qlg.
Module QaiD.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QfA Qaz QaiC Q8u.
Theorem YdbC input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b,reached QG.entry_call start YaV b/\reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory b ptr ->YQ0 probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(Ydb8 input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&bs&At&From&Bo&Low&Room&P&O&Tab&Before&Below&Front&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YKJ s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(Ycyi _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>destruct(Ycym _ _ _ Mb A(proj1(proj2(proj2 Kept)))H)as(Builder&lo&Limit&Pt&Bt&Kt)end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
lazymatch type of End with reached _ ?t _ _=>exists t end;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|split;[exact End|]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kt,Keep;try reflexivity;lia.
Qed.
End QaiD.
Module Q4v.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QfA Qaz QaiC Q8u Qlg QaiD Qdp Qdw Qac.
Theorem YdbD input ctxt s0 k first lower ptr b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)first ->Yl first=Yl b ->Ya first(strlit "target")ptr ->lower<=clock first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory first ptr ->YQ0 probe ptr.
Proof.
intros D start At Hit Frame Target Cut Prior Saved.
destruct(YdbC input ctxt s0 k first lower ptr D(Yn _ _ _ _ _ _ At Hit)Target Cut Prior Saved)as(other&Other&Rest&Word).
assert(other=b)by(exact(YfH start other b(evaluate_decls_functions _ guestAst s0 D)Other At));subst other.
intros q probe Reach Eq;apply(Word q probe Reach);rewrite Eq;exact(f_equal(fun st:state 64 _=>memory st ptr)Frame).
Qed.
End Q4v.
Module QaiE.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB Quk QbE Qai QaM QaYI Qem QaYJ QxH QiQ QaYK QaS QaYL QeK QiT Qcz Qsh QMS QLV Qbv QaRZ Q9V QaYC QHX Q1U.
Import QjR QcE Qan.
Theorem YdbE {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdZ 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->112<=w2n owner ->88<=w2n target ->w2n target+8<=w2n owner ->memory done_ target=memory sys target.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YtW start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycw2 start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
pose proof(Ycw6 start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.Qvb.YcaR start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
assert(F2:older_words second done_ base).
{ apply(Ycvx second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot|change(YHB(Yl second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_&_&_&K0);destruct F1 as(_&_&_&K1).
rewrite(F2 target Above Below);change(memory(Yl second)target=memory sys target);rewrite Frame;change(memory after target=memory sys target).
rewrite(K1 target Above Below);change(memory(Yl mark)target=memory sys target);rewrite E;exact(K0 target Above Below).
Qed.
End QaiE.
Module QaiF.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ QaiE.
Theorem YdbF input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st target=memory sys target/\reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya1 st bs pl rows n bo arr tx log builder/\exists result,Yl result=Yl last/\Yd7d sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yd7e input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qvb.YcaR start sys mid mark after target M(Yae _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycvy _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:Ya1 second bs pl rows n bo arr tx log builder)by(change(Ya1(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd7b second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc5 second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st target=memory sys target)by(exact(YdbE start sys mid mark after second st target lower tx h M(Yae _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(ex_intro _ result(conj Final Cont)))))))))).
Qed.
End QaiF.
Module QaiG.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qahn Qii Qrh Qa4.
Theorem YdbG input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->Ya sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Ypq _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yl last)target=memory st target);now rewrite Eq.
- assert(MarkG:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5G en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya1 before bs pl rows n bo arr tx log builder)by(change(Ya1(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y4P start sys target M(Yae _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YP _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yh)by(rewrite<-(Ylt _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked) (Yi guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)),
(proj2(Yal _ _(proj1 nibble_key_checked)YC1 post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(Yn _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(YjW before done_ target rv(YP _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yl last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(Yl before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept(n2w 88)(w2n bs+80-88)target);[change(memory(Yl en)target=memory st target);now rewrite Entry|left;unfold Ybq;right;right;right;right;right;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End QaiG.
Module QE9.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs.
Theorem YdbH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YE bs in mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,Ybq bs pl rows n log bo arr builder tx base bytes ->YB base bytes a ->
(w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y4O entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd7r u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a(or_introl Region)Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Theorem YdbI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YE bs in mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run Low High.
eapply(YdbH s t bs pl rows n bo arr tx log builder ret a M G Buf Lo Floor Run(n2w 88)(w2n bs+80-88)).
- unfold Ybq;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n a+8<=w2n buf);lia.
Qed.
End QE9.
Module QaiH.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym QaiF QaiG QE9 Qb7.
Theorem YdbJ input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin target=memory sys target/\reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_code)lookup/\
evaluate(Yi guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya1 lookup bs pl rows n bo arr tx log builder/\Yd7c sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder.
destruct(YdbF input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd7j input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:Ya1 result bs pl rows n bo arr tx log builder)by(change(Ya1(Yl result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YYq start lookup next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:Ya1 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd4u result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(YmG input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YdbI lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yl result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(YdbG input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End QaiH.
Module QaiI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM.
Definition system_fields:=match YbSL with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YMh system_fields.
Import QaM QpN QAH Qp3 QpV QqW QiH Qbw QvS Qai QbE Quk Qaa Qab Qbz.
Theorem YdbK {F}(start last:state 64 F)msg ptr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhl last ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yj last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeG _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdJ _ _ _ _ _ Steps)as Reach.
pose proof(YaE _ _ _ _ Reach)as Order.
pose proof(YL3 start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbSX),(proj2 YbSX)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YQ _ _ _ _ B Map)as Mu;destruct(YbSB st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcR9 ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End QaiI.
Module QaiJ.
Import QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QaiH QahH QaiI Qdw QiH.
Theorem YdbL input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yj wrapper msg 24=Word target/\reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcW wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdbJ input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(YmG input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd7t lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:Ya1 ready bs pl rows n bo arr tx log builder)by(change(Ya1(Yl ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd7m YGu Yll Yhl ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y1k sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaO _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczU input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHU _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHU _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
destruct(YdZV _ _ _ _(Yi guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(YcvN sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdbK start wrapper msg target lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yl ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y5w ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YczZ ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End QaiJ.
Module QaiK.
Import QB1 QaA Qbo Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qa6 QaiJ QB1 Quk QvS.
Theorem YdbM input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists en mid frame msg te before returned out tx log builder target,Yj en msg 40=Word(n2w 30000000) /\Ya sys(strlit "target")target/\memory en target=memory sys target/\Yj en msg 104=Word target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
reached(Yi guestFn_process_unchecked_system_transaction)sys Ycj en/\
evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\Yg1 en msg te/\
(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 en bs pl rows n bo arr tx log builder/\(exists fence first,YcW en bs pl rows n bo arr tx log builder msg fence first) /\YfZ en msg bs/\
reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\
Ya before(strlit "out")out/\Yl before=Yl returned/\
exists entry,reached(Yi guestFn_process_unchecked_system_transaction)sys Ybf entry/\
reached Ybf entry Ycj en/\evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdbL input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(wrapper&last&msg&tx&log&builder&target&Target&OperandEq&To&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm).
pose proof(YaE _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yj wrapper msg 40=Word(n2w 30000000)).
{ refine(proj2(Ybdm start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YL3 start lower M(Yae _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YIt start wrapper msg lower M(Yae _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Y8T input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:Yg1 wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd7z input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
destruct Inputs as(actual&Lower&UpperT&Cell24&Cell32&Cell104&Cell136&ZeroTail).
rewrite To in Cell24;injection Cell24 as<-.
assert(Inputs:YfZ wrapper msg bs)by(exists target;auto 8).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YKa _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya1 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd7x entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:YcW en bs pl rows n bo arr tx log builder msg fence first)by(exact(YCg entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YfZ en msg bs)by(exact(Y0H entry en msg bs h stop Inputs Prefix(YOU entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Room:w2n msg+176<=w2n h)by(exact(YOU entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap&o&f&Heap&_&_&BFit&TFit&_);unfold Yo in H0,Heap;rewrite H0 in Heap;injection Heap as<-.
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:Yj en msg 104=Word target).
{ unfold Yj;rewrite Keep;[exact Cell104|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]|];split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(Yn _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply YaS|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End QaiK.
