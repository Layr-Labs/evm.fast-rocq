From Candidate Require Import ProofBatch0006 ProofBatch0057 ProofBatch0035 ProofBatch0002 ProofBatch0024 ProofBatch0000 ProofBatch0012 ProofBatch0007 ProofBatch0025 ProofBatch0013 ProofBatch0077 ProofBatch0036 ProofBatch0047 ProofBatch0065 ProofBatch0055 ProofBatch0040 ProofBatch0087 ProofBatch0086 ProofBatch0074 ProofBatch0076 ProofBatch0011 ProofBatch0003 ProofBatch0078 ProofBatch0059 ProofBatch0088 ProofBatch0135 ProofBatch0134 ProofBatch0070 ProofBatch0054 ProofBatch0051 ProofBatch0116 ProofBatch0064 ProofBatch0045 ProofBatch0061 ProofBatch0001 ProofBatch0073 ProofBatch0084 ProofBatch0023 ProofBatch0038 ProofBatch0041 ProofBatch0032 ProofBatch0034 ProofBatch0039 ProofBatch0117 ProofBatch0069 ProofBatch0053 ProofBatch0068 ProofBatch0044 ProofBatch0067 ProofBatch0028 ProofBatch0080 ProofBatch0085 ProofBatch0089 ProofBatch0093 ProofBatch0090 ProofBatch0125 ProofBatch0095 ProofBatch0052 ProofBatch0118 ProofBatch0075 ProofBatch0046 ProofBatch0020 ProofBatch0029 ProofBatch0021 ProofBatch0058 ProofBatch0019 ProofBatch0037 ProofBatch0018 ProofBatch0082 ProofBatch0079 ProofBatch0071 ProofBatch0056 ProofBatch0083 ProofBatch0014 ProofBatch0022 ProofBatch0004 ProofBatch0026 ProofBatch0043 ProofBatch0062 ProofBatch0010 ProofBatch0005 ProofBatch0060 ProofBatch0120 ProofBatch0105 ProofBatch0063 ProofBatch0126 ProofBatch0101 ProofBatch0066 ProofBatch0092 ProofBatch0129 ProofBatch0072 ProofBatch0133 ProofBatch0124 ProofBatch0009 ProofBatch0130 ProofBatch0121 ProofBatch0123 ProofBatch0104 ProofBatch0091 ProofBatch0081 ProofBatch0127 ProofBatch0128 ProofBatch0131 ProofBatch0114 ProofBatch0132 ProofBatch0115 ProofBatch0119 ProofBatch0103 ProofBatch0094 ProofBatch0100 ProofBatch0102 ProofBatch0049 ProofBatch0097 ProofBatch0099 ProofBatch0098 ProofBatch0042.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE Require Parameters.
Module Qcjr.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import SourceSemantics Parameters.
Import QCc Q9n QbIZ QbIY QeJ Qn1 QfG Qjn QGM QbQ QZ Qae Qad Qbg.
Import QpQ SiteTracker QM3 Q7g.
Import QbKG QAX Qci3 Qchx Qap QbY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QPm QHb QaR QaI Qa9 QaA Qaq Qbh QcCT.
Section LoopRegions.
Context(start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.
Local Definition Inv(s:S):=layout s/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\
Yip s written second/\forall a,watch a ->memory s a=memory head a.
 
Definition reserved_loop_live u:=Inv u/\Data u.
Theorem reserve_loop(s:S)fresh:reserved_loop_live s ->Y7 s bs tx msg fence first fresh ->
(Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh/\YbA s msg) /\
Yip s written second/\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros(((hp&a0&b0&X&H&A&Cap&Pair&Bound&Pre&Cov&RC&Idx) &
((RT&Cat) &Sep) &Tb&Wt) &_&Rest)New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(YhjB s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&O&R&W&Group&_).
unfold Yo in Ptr,H';rewrite Ptr in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvz s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvz s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(Yvz s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Lemma reserved_loop_same s t:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B(A&C);split.
- destruct A as(L&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yo t h)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yyd s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(YuJ s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s/\Data s.
Proof.
intros((L&Rest) &Dat);exact(conj(conj(Yfqe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End Qcjr.
Module Qcjs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam QtK QO0.
Import QpQ SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QU Qor Qalg Qci QcA Qeq SiteTracker Qd0 QJ Qaf.
Import QO0 QaN QtI QbIx Qam Qao QpQ QbIy QaC Qa0 Qjn QUS Qqo QtW QT QQ Qab QN QZ Qac QbEL Q18 Qb3 Qaq.
Import SourceSemantics Parameters.
Import Qco QpD QbL Qmd QfE Qfl Qc4 QaS Qdx QaM QG Qvi Qi3 QfR QdA Qcs Qax QcR QaV Qaa Qad Qae Q9n Q1u.
Open Scope N_scope.
Import QcCJ.
Definition YitD f:=YJg f&&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma YitE f:YitD f=true ->YJg f=true/\f<>strlit "validate_authorization_checks".
Proof.
unfold YitD;intros W;apply andb_prop in W as(A&N);split;[exact A|intros ->;discriminate N].
Qed.
Import QcCM QcCL QbKo.
End Qcjs.
Module Qcjt.
Import Qcjs QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import SourceSemantics Parameters.
Import QCc Q9n QbIZ QbIY QeJ Qn1 QfG Qjn QGM QbQ QZ Qae Qad Qbg.
Import QpQ SiteTracker QM3 Q7g.
Import QbKG QAX Qci3 Qchx Qap QbY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u/\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Lemma loop_live_same s t:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B(A&C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import QcCJ QcCM Q1u QaT QHG.
End loop.
End Qcjt.
Module Qcju.
Import QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Import Q2a QcDH Qci4 QnQ QRh Qb35 QbA.
Open Scope N_scope.
Theorem YitF {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(Yz7 in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yj s(YKk in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcV s tx ->(forall off,off=16 \/off=48 ->Yj t tx off=Yj s tx off) ->YcV t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq&Hq&Rd)SlotK.
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QRh.YlQ _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YoX _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(Yhjs off Hoff)as(spec&Tin&Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:Yj s tx(record_offset spec)=Word(Yx kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(Ycn5 t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(Yirj s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
Lemma YBj {F}(s t:state 64 F)tx:YcV s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YcV t tx.
Proof.
intros(h&H&Rd0)Me Ge Dm Bm.
exists h;split;[unfold Yo;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r&Sl&Ry).
exists r;split;[unfold Yj;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End Qcju.
Module Qcjv.
Import QHN QM5 QSy Qcjk QaD QkZ Qaz Qcju Q2a QcCy QcD2 QcDe Qci QYO Qbu QgI QcD Qcjr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QrE Q9l Qbe Qah Qac QOv Qao QaV Qa2 Qag ProtectedGlobal Qb3h QxK QaM QdT Qb0I Qam.
Import Qcy Qbn Qgg Qyd.
Import QTE Qb3i QAX QcCR Qci3 Qchx QG Qap QY QZ Qbg QcR Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yi guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcjt QCc QbKG Q7g QVw QM3.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya53:forallb(phrase_tree_check Ytm account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YJ<=w2n tx/\
Yei tx log u/\Ypb u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yi guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcV u tx).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yeqv q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=YeN(fun q=>Ytm q||Ylr q) (phrase_tree_check Ytm account_leaf 8)b.
Lemma getter_plan:reader_plan(Yi guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YBj s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,Ytm q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaX o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y0S in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(Y9L a A)as[tab ->].
destruct(YQG tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YkA tab)(strlit "htab_set")(Ym8 tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbN body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y1j(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y1i sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YWv sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbI name _(Ybx name 5) (Yi guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbI _ _(Ybx _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg).
{ exact(YGC sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YFm sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuJ sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yuv sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YSa input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbI _ _(Ybx _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu8 sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YSa input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yd0 body call Live body).
{ refine(YZR body call Live(fun q=>Ytm q||Ylr q) (phrase_tree_check Ytm account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(Ydq no_reads Yhb a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbN body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeqU body call Live lower Ytm account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qcjv.
Module Qcjw.
Import Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition YitG(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")
|_=>false end.
Local Example observe_recovery:Ydun YitG=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")Ynm Ykx=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YitH input ctxt s0 k(x t:S)site args b ls rt o hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->Yo entry hp ->w2n hp<=w2n Yz ->
(forall a,w2n YG<=w2n a ->YhA start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Mark:YitG site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(Ydup start x YitG site M(Yae _ _ _ D)
(YGW _ _ D)observe_recovery Mark G)as(digits&Hp&W&_).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(YbN _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ykx)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:YaJ(w2n a+8)(globals entry))by(exists hp;auto).
refine(YfwN start entry a digits M(Yae _ _ _ D)Re Al8 Sp(Dig _ Hp)_ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Re))
(eq_refl:keeps_key Yhy YKp Ykx=true)Path));exact W.
- intros a High;exact(Yg3 Ykx entry a Cx(YfoB input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(Yar _ _(proj1 decoder_keeps_ws) (_,entry)Cx recovery_ws _ _ Run).
Qed.
End Qcjw.
Module Qcjx.
Import Qcjv QZR Qa2 QkZ QaD QHN QM5 Qaz Qcju Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Ykx=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->Yip entry written second ->loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YbN _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YitH input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ykx)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YO1 _ _ _ _ Re)(Yae _ _ _ D)).
pose proof(Yuv entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yx(auth_row written a0))with written in L;lia. }
destruct(YflD entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZt o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfwQ entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbI _ _(Ybx _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End Qcjx.
Module Qcjy.
Import QdW QbKK Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QZX QeJ Qb3k QtL QdB Qep Qb3j QQr QfG Qb36 QbKJ QiG.
 
Theorem YitI {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcM s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns warm ->List.NoDup(map Yx warm) ->YAN s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yj s msg 152=Word dst ->
(forall row,List.In row warm ->Yx row=dst ->YaB s hp row) ->Yb6 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=Ywc parts hp top in
w2n hp<=w2n top/\Ypc hp parts records zones more records zones/\YcM t top dir more records zones/\
YAN t top more records zones msg/\List.Forall2(YaR t msg)message_access_rows later/\
Yc1 t top owns later/\(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,Yen s hp dir parts records zones b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit&Query)M T K V Run.
pose proof(Yeb7 s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yj s msg 152=Word(Yx item))in S;change(Yau item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yx item<>Yx r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,Ycz key(Yau item)x ->exists b len,Ym0 owns rest b len/\YB b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yer5 s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)as(top&arrays&Ptr&Al&Span&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaR t msg)message_access_rows(YdD item arrays::rest)).
{ apply(YUA t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(YdD item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(YXC hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(YdD item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qez QDs QSn Qb3 QZX QeJ Qb3k QtL QdB Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM.
Import words alignment.
Import QawA Qf6 Qas Qa3 Qaq Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag QQ QG QN QT QJ Qaf QU Qae Qad Qab Qaa Q2N QWL QaI QawB Qb3 QA6 Qb4I Qb2v Qcp.
Import Parameters.
Import Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7.
Open Scope N_scope.
 
Theorem YitJ {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:YwY s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybd s h target ->Yx target=dst ->YaB s h target) ->Yb6 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(YwY t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YbA t msg) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(Yfqq s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final&Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>(Ycx parts records zones packet bytes/\YAN t top parts records zones msg) /\
(forall b len,Yen t top dir parts records zones b len ->X b len)).
assert(After:YT1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(Yfqp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet&Heat) &Cov).
destruct(Yfqt s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=Yfqs owns msg old fresh index)in*.
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Q:Yb6 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]]. }
destruct(YitI s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))Q M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep&ReadCells).
exists top,(Ywc parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(Yeb4 s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YvX s t hp top dir parts(Ywc parts hp top)records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Yeoy t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qcjy.
Module Qcjz.
Import QcD1 Qjn QGM QzI Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG QcCT QcCS QbKb QRh QbJr Qoy QbKf Q2P QiI Qbq Qn0 QSn Qk4 Qdc Qcj Qbh Qb9 QjH QR6.
Open Scope N_scope.
Import Q5t Qci7 Qfh Qcjy Qb9 QCc Q7g QdW QjH.
Theorem YitK {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64)ret:mapped s ->Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->Yj s msg 152=Word dst ->Yj s dst 72=Word(n2w 0) ->w2n key+20<=dimword 64 ->
(forall x,Ycz key(20)x ->exists b len,Kx b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\
(registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\
Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\
(forall b len a,owns b len \/Kx b len ->YB b len a ->memory t a=memory s a) /\
(forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell) /\
Yj t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:YdQ s hp(YsS Yml written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfrb s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Ym0 owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YqH s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,Ycz key(20)x ->exists b len,K b len/\YB b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhjB s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Strong:forall h target,Yo s h ->Ybd s h target ->Yx target=dst ->YaB s h target).
{ intros h target P R E;apply(Yirp s h target R);now rewrite E. }
destruct(YitJ s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo)Slot Strong(conj Fit QKK)M T Kk V Run)as((RCt&Ixt) &FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YlQ s h1 hp Ptr H)as E1;subst h1.
assert(G:Yc1 s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_&SlotI) &Dw&_).
change(Yj s msg 152=Word(Yx item))in SlotI;change(Yau item=20)in Dw.
assert(Ai:Yx item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yx item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yaw(fun c k=>c=base/\k=bytes)item ->YB base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ykr s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(YhjC item bq nq Ap)Cc). }
assert(Q:forall x,Ycz key(Yau item)x ->exists b len,Ym0 K((os++fs)++rest)b len/\YB b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeIa s t hp K(os++fs)item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence)H Al Cap(Strong hp item H Ri Ai)GK Run)as(top&arrays&Ht&At& (Sp1&Sp2) &Origin&Rm&G2&_).
set(mv:=YdD item arrays)in*.
assert(Am:Yx mv=dst)by exact Ai.
pose proof(YaQ t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(YfrC s t bs tx msg fence first owns X hp os fs(item::rest)item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&HPcat&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YlQ s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YB9 s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(Ycw s hp _ _ _ _ Rix Bi Si(Yx index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yaw(fun c k=>c=Yx index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
exact(proj2(Ix hp index H Name Ready(Yx index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:YRH s t(Yx index)).
{ intros c Cc;exact(Keep(Yx index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfrD s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:YdQ t top(YsS Yml written)[auth_row written a0;auth_row second b0]).
{ apply(Yxd s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(Ycw s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yaw(YZ row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhjw s t t hp top X[auth_row written a0;auth_row second b0]mv Yml written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(YdY t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhjB t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yeg t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YZ mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfrB t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(Ycw t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(YdY t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YLl s t hp item key value ret Ri H Cap M Ti Kk V Run).
+rewrite<-Ai;exact(YcTg t top _ _ _ _(proj2(proj2(proj2 Rm)))).
Qed.
End Qcjz.
Module Qck0.
Import Qcju Q2a QcCy QcD2 QcDe QcDJ QcDK QcDL Qcjq QqS Qcjr Qcjz Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark(s t:S)key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->Y7 s bs tx msg fence first Kx ->Yb6 20 Kx key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\YcV s tx ->live t/\YcV t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Slot:Yj s msg 152=Word tab).
{ unfold Yj;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:Yj s tab 72=Word(n2w 0)).
{ unfold Yj;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,w2n Yz<=w2n a ->memory t a=memory s a) /\
Yj t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(Yij s bs tx msg fence first owns _(proj1 Sc)
(Yij s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Ycz key 20 x ->exists b len,(Kx b len \/R b len) /\YB b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct(YitK s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YdY t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(YitF s t bs tx msg fence first owns None(Build_record_table 152 20 24 4)tab key value ret(proj1 Sc)ltac:(now left)I Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhkP t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YB;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Yki|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+exact(eq_trans Warm(eq_sym Free)).
+apply Mw;lia.
+apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)tab key value ret M Fr Sub ltac:(now left)I Slot T K V Run _ Data).
intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qck0.
Module Qck1.
Import Qcju Q2a QcCy QcD2 QcDe QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark(s t:S) (block:bool)row dst key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->List.In row(Yz7(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->Yj s(YKk(Some block)bs tx msg)(record_offset row)=Word dst ->Y7 s bs tx msg fence first Kx ->Yb6(record_key_size row)Kx key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\YcV s tx ->live t/\YcV t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,w2n Yz<=w2n a ->memory t a=memory s a) /\
(forall h r,Yo s h ->Ybd s h r ->Yj s msg 152=Word(Yx r) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(Yij s bs tx msg fence first owns _(proj1 Sc)
(Yij s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Ycz key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\YB b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct block.
- destruct(YhkO s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(YdY t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(YhkM s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(YdY t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(YitF s t bs tx msg fence first owns(Some block)row dst key value ret(proj1 Sc)Member Off Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhkP t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YB;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Yki|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yj s msg 152=Word(Yx r))in Sl.
assert(E:tab=Yx r).
{ unfold Yj in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YZ r(Yx r)88)by(left;auto).
pose proof(YP4 s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YB;rewrite Yq by lia;lia.
+apply Mw;lia.
+apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some block)row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+destruct block;[exact I|];split;[|intros ->;change(List.In 16[8;24;40;56])in Off];simpl in Off;lia.
+intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qck1.
Module Qck2.
Import Qcju Q2a QcCy QcD2 QcDe QcDJ QcDK QcDL Qcjq QqS Qcjr Qck0 Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Import QbJu Qc6 Qgg Qyd Qag Qck1.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Theorem loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YkA field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(Ym8 field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->live call/\YcV call tx ->
(match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yb6 20 Kx key
end) ->live z/\YcV z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (Ym8 field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YAl x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true YaF dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left)I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 8 20 24 32)dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(now left)ltac:(now left)Slot R Q Dst Key Val Eval Seed).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpj start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 40 52 56 8)dst key(n2w 1)v owns Mx Rec Sub Pl Bo Link
ltac:(unfold Yz7,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(YnA key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key(n2w 1)v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End Qck2.
Module Qck3.
Import Qck2 QcjZ QHN QM5 Qb6 QcjU Qci4 Qcju Q2a QcCy QcD2 QcDe QcDJ QcDK QcDL Qcjq QqS Qcjr Qck0 Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Import QbJu Qc6 Qgg Qyd Qag Qck1.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YkA field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(Ym8 field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call/\YcV call tx) ->Yei tx log call ->Ypb call tx fence ->
(match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yb6 20 Kx key
end) ->(live z/\YcV z tx) /\Yei tx log z/\Ypb z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (Ym8 field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YAl x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(Yz7 side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yj call(YKk side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx ->
(match side with Some block=> (block=true ->row=YaF) /\Yb6(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->Yei tx log z/\Ypb z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(Yij call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaF Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpj start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold Yz7,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(YnA key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Qck3.
Module Qck4.
Import Q6C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QAJ QdY Qde QbZ QkA Qew Qfw QdR Qns Qag Qcc QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Import Qae QOx Qyk Qbm Qay QZ Qad QhF QZD Qpm Qbb QDx QaH QJ QaL.
Import lemmas.
Import Q6B.
Import extra.
Import QaZ QfH QeA Q4g Qcd Qzk QsK QaP Qb07 Qas Qa3 Qbh Qcp QeQ Qby Qql QHM Qac QbP.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Theorem YitL {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yi guestFn_set_code)s YiJ en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "journal_n"] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s/\be en=be s/\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdU en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(Ydv q rest c last ret(Ymq q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Yc5 c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPF(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbI k _(@Ybx F k 6)deposit_hash_statement(All k K)c u None(YP _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfsw c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YP _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yz);lia.
Qed.
Import Q6B.
Import extra.
Import QagO QiO.
Import QbLE Qait Qbo QbLD Qac Qpj.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YitM {F}(s t:state 64 F)hp hash ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "h")hash ->evaluate(YYP,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YYP s(Yi guestFn_modify_state_commit)en/\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold YYP in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest s _ _(Ymq q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child YYP s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Ydd2 s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest u _ _(Ymq q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybe u _ _ _ Au)).
destruct(ProofBatch0088.QbLD.Yfso u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yo;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yz);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest v _ _(Ymq q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Yc5 v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yi guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Ypj _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(YlD(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd4w s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbI key _(Ybx key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qck4.
Module Qck5.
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
Import QaB QY QT QU QOK QZ QaD QcSW QgU QaxP QkZ Qaaj QaH QQ QJ Qac QMn QcSX Qi5 QN Qda Qae Qay Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Theorem YitN {F}(s t:state 64 F)hp tx log tab key val ret field:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->aligned 3 hp ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n hp ->List.In field[16;48;64] ->Yan s tx field tab ->Yzm s tx log ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached(Yi guestFn_jset)s(Yi guestFn_htab_set)en/\
evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\w2n n<YbH/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\Yxo s en hp log/\ Yzm en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot(Hist&num&Count&CapN&Targets)Run.
set(root:=Yi guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(Yd4f root start s t hp log tab ret M H Fit Bound J Cap T At Run)as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(YiMs root start s t hp log n tab ret M H Fit ltac:(lia)J Cap Count T Al0 At Run)as(top&other&_&Reach&_&_&_&_&_&Ph&Retained&Older&_).
pose proof(YiMt s z other(proj1 M)Site Reach)as<-.
unfold Yo in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(YeMW root start s t hp log n tab ret(fun tb _=>exists off,List.In off[16;48;64] /\Yan s tx off tb)M H Fit ltac:(lia)J Cap Count T(ex_intro _ field(conj Field Slot))Targets At Run)as(_&zz&_&Reach2&_&_&_&_&_&_&NewTargets).
pose proof(YiMt s z zz(proj1 M)Site Reach2)as<-.
pose proof Count as N.
destruct(YaD journal_increment(Seq Yd4g(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd4g u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaD Yd4g _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yh).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached(Yi guestFn_jset)s(Yi guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(YbH)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(YeZo s z en tx log hp next n Hist Count H Older D B
ltac:(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size)Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+change(FLOOKUP(globals z|+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+rewrite Yq by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb&ky&val0&Cell&K0&V0&off&I&Dom&Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
*assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
*change(Yj z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold Yj;rewrite Older;[exact Sl| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qck5.
Module Qck6.
Import QaI QaR QcSO Qb8f QXe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb3 Qbd Qar Qez QY QT QU QNb QZ Qcm Qb4c QaD QtH QkZ Qb2w QQ Qa9 QFl Qbpp Qbs ProtectedGlobal Qb9 QMn QaI QN Qaq Qas QaQ Qae Qbq QaW Qcp Qb4b Qcj Qcu Qgr.
Import QjS Qa3 QIf QGS QeQ.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma YitO(s t:state 64 F) (in_block:bool)row tab key value ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log YJ ->Yax s ->
(in_block=true ->row=YaF) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yzm s tx log ->Yzm t tx log.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yx(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:Yc1 s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaP s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya8 s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya8 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YeoM s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,extra b len ->YB b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczr s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
intros(Hist&num&Count&Room&Targets).
assert(Check:globals_check journal_key(routine_keeps_global journal_key 16) (Yi guestFn_htab_set)=true)by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _(@Yv5 F journal_key 16)_ Check s t _(proj1 M)Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off FitO;unfold Yj;apply(proj2 Tframe);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Range _ _ Log)as(_&_&LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->Yj t(Yg2 log i)off=Yj s(Yg2 log i)off).
{ intros i off Lt FitO.
destruct(Yx5 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply(W _ _ _ Log);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold Yo in H0,P;rewrite P in H0;injection H0 as<-.
rewrite Ct in C0;injection C0 as<-.
destruct(Hist hp num H Count off I)as(r&S&Tr&Away&Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->Yj t(Yg2 log i)o=Yj s(Yg2 log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(Yx item=Yx r))eqn:Match.
+apply bool_decide_spec in Match.
assert(E:r=item)by(exact(Ya8 s hp hp r item(proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(YdD item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
*intros b len b' len' [-> ->]Seg;apply(proj2(proj1 Kept(YdD item a)ltac:(apply in_elt))_ _ _ _ Log Seg).
*refine(YLi s t log(w2n num)(w2n num)hp stop item(YdD item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(Y7L hp item ky stop Region(proj1 Span)).
-- exact(YiMa t hp item ky stop a Fresh Region New(proj1 Span)).
+assert(Ne:Yx item<>Yx r)by(intro E;assert(Bb:bool_decide(Yx item=Yx r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(YLi s t log(w2n num)(w2n num)hp stop r r(N.le_refl _)eq_refl KeyFrame(fun k R=>Y7L hp r k stop R(proj1 Span))Saved))].
apply(YqF t hp stop r(proj1 Span));apply(Yeq s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec&Mem&Eq).
destruct(Ybn s tx _ fresh spec Tx Mem)as(xs&q&ys&E& ((_&Gq) &_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(Yj s tx(record_offset spec)=Word(Yx q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(Ya8 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb&ky&val&Cell&K0&V0&off&I&D&Sl).
exists tb,ky,val;rewrite !Record by(clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End Qck6.
Module Qck7.
Import Qck6 QdB QaW Qbh QT.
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
Import Qb1 QY QNT QNb QZ QaD QtH QkZ QMn QQe QN Qaq Qas QaQ Qae QaW Qcu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QHN Qbo QaR Qwh QRh.
Import Qb0B Qb8H Qa9 QaH Qbq QM5 Q0z Qtn.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci4 QcjX QnQ QbN9 QQ Qaf Qaa QU QaP QbQ.
Import Qb8g QcjY Qb8e Qb3 Qoy Qb8E Qd6 QcTn Qayc Qa3 QSn Qbd.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns log YJ ->List.In row tx_rows ->record_offset row<>32 ->Yj s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yb6(record_key_size row)owns key ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yei tx log s ->Ypb s tx fence ->Yei tx log t/\Ypb t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run(Links&J)St.
split.
- split.
+exact(Yf3u s t bs tx msg fence first owns false row dst key value ret
Group Bs Tx Links ltac:(discriminate)Member Slot M T K V(or_intror Q)Run).
+exact(YitO bs tx log msg fence first owns s t false row dst key value ret
Group Bs Tx Log Links ltac:(discriminate)Member Slot M T K V(proj1 Q) (proj2 Q)Run J).
- refine(Yit5 s t bs tx msg fence first owns(Some false)row dst key value ret
Group Member Diff Slot M T K V Run St _).
pose proof(proj1(Yirm s t bs tx msg fence first owns(Some false)row dst key value ret
Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp&_&_&_&_&_&_&_&Bound&_).
unfold Yj;apply(Keep tx 72 _ Tx).
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qck7.
Module Qck8.
Import Qb2y Qck5 Qck7 QHN QM5 Q0z QcSP Qbq QaH Qtn QaR QMn.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qb8R QbP Qar QY QT QU Qdz QbF QZ QaD QQ Qab QdB QJ Qac Qb9 Qwh Qb8g QcN Qb3q QiL Qb8S Qi5 Qaq QaQ Qae QaW Qcu.
Open Scope N_scope.
Import alignment.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns bs 80 ->owns tx 72 ->owns log YJ ->Ybt s log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Yb6(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yei tx log s ->Ypb s tx fence ->Yei tx log t/\Ypb t tx fence.
Proof.
intros Ms OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybn s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YitN s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YVB s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yax en).
{ refine(YMZ s en bs tx msg fence first h top owns log YJ 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Ypb en tx fence).
{ refine(Yit4 s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je)Se)as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YA9 fin t tx log End Jf))|].
change(Ypb(Yl t)tx fence);rewrite End.
exact Sf.
Qed.
End Qck8.
Module Qck9.
Import QbP Qcjr QcD0 Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Theorem reserved_sponge_frame(start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:mapped entry ->Yo entry hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top ->w2n top<=w2n Yz ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n Yz<=w2n a ->memory t a=memory entry a) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in
live entry ->live t/\(YcV entry tx ->YcV t tx).
Proof.
intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&Grp).
pose proof(YlQ entry hq hp Hq H)as ->.
pose proof(Yuv entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlQ entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(Yhjv entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWM entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yeg t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(Yhjx entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia)Dm Bm(fun a Bound Hi=>Band a ltac:(lia)Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuJ entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(Y2P child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YUd entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqq t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qck9.
Module QckA.
Import Qcjv QZR QSy Qck4 Qaz QgJ Qcjk QkZ Qck8 QaW QU QbP Qcjr QcD0 Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Qck9 Q6C QHM QbiT QdB Qb3 Qne Qag Qax Qjn Q19 QG Qac.
Import lemmas.
Local Abbreviation root:=(Yi guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynm root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in
live owns s ->exists en fin,reached root s YiJ en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
live larger en/\Yb6 32 larger hp/\(YcV s tx ->YcV en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(YlQ _ hq hp Hq H)as ->.
destruct(YitL s t hp clen _ _ _ ret Ms H Cap Clen(Yft1 start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ylx hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yz)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgrP s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YB].
rewrite(YnA hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End QckA.
Module QckB.
Import Qck4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qap QkA QbLD QHM QcA Qpj QbJ QU Qay Qyk Qew.
Import asm.
Import Q7R.
Import extra.
Import Q5u Q6B QbLF Qbo Qac QY Qpj QU Qab Qad Qae QZ QbLE.
Import Parameters.
Import QbLG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qne Qag Qax.
 
Local Example updates_ws:keeps_key(strlit "ws")Ynm Yfsp=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiJ.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yi guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem YitP t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y49 YH3 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfsp).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(Ydv g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiJ s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yqs _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YH3 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y49 YH3 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfss s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YQ _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(apply G;discriminate)ltac:(intros k[<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(YlD(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YitM c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YQ _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (Yn _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1(path_mapped _ _ _ _ M Body))updates_ws Visit))Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End QckB.
Module QckC.
Import Qcjv QZR QSy Qck4 Qaz QgJ Qcjk QkZ Qck8 QaW QU QbP Qcjr QcD0 Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Qck9 Q6C QHM QbiT QdB Qb3 Qne Qag Qax Qjn Q19 QG Qac.
Import lemmas.
Local Abbreviation root:=(Yi guestFn_set_code).
Import QckA QckB QiI Qbo.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in
Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\YcV x tx in(forall en x y v dst desc,reached root s YiJ en ->reached YiJ en(Yi guestFn_jset)x ->Yb6 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yj x tx 48=Word dst ->Q x ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->YcV s tx ->(live owns t/\YcV t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(YcV(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YitP en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
destruct(Same fin t(YQ _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(YdY t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End QckC.
Module QckD.
Import Q2a QcDe Qb3q Qcjw QcGe Qb3o Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import QAX Qci1 QCK QeJ QfG Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA u msg).
Theorem loop_journal_data(s t:S)hp top cnt:mapped s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->globals t=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->YQ4 s t hp top log ->YH ev ->owns log YJ ->YbO bs tx log bo arr floor ->P s ->Scan t ->P t/\(YcV s tx ->YcV t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned(BL&LB&BA&AT&AF)
((Sc&_) &Cache& (Storage&cap&Hcap&Account) &Link& (src&From&Src) &dst&To&Dst)St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Fp&_).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:Yo t top)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:Yxo s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(Yhl0 s t bs tx msg fence first owns log YJ hp top Tables Owned ltac:(lia)ltac:(lia)R Ptr After(proj1 Span)Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(YerR s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _)Storage Account Ts Dom Byte Old)as(Empty&Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(Yhqq t tx hp top Ready(proj1 Span)))))|].
split.
- unfold Yj;rewrite Write;[exact Link| |];destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n hp<=w2n top<=scratchStart)in Span;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->Yj t msg j=Yj s msg j).
{ intros j Hj;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w&item&Gaps&Place&Live0&Journal&Group) &
(u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ymu w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yij s bs tx msg fence first owns _ Tables(Yij s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YB b len a/\
~(w2n log<=w2n a<w2n log+YJ)).
pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:Y7 t bs tx msg fence first R).
{ refine(YVB s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned)_ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a(_&b&len&O& (Low&High) &Away);apply Old;[|exact Away].
destruct Full as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:Ycf t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrr s t w bs lo hi(Yx item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Yki|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:YaC t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yiz s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YtY s hp item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YB in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(YdY t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(YdY t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End QckD.
Module QckE.
Import Q2a QcDm QCc QcDl QZX QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Definition commit_layout(s:S):=Lay s/\Scan s owns/\Yip s written second/\
forall a,(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a ->memory s a=memory head a.
Theorem YitQ(s t:S)row dst key value ret:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->Yeoh s row dst ->Yj s tx(record_offset row)=Word dst ->Yb6(record_key_size row)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->commit_layout s ->commit_layout t/\
((record_offset row=16 \/record_offset row=48) ->YcV s tx ->YcV t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot(Fit&Cover)T K V Run(L& (Sc&Ix) &Tb&Wt).
pose proof(Yij s bs tx msg fence first owns owns(proj1 Sc) (proj1 Sc))as Full.
destruct(Yhl9 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt&St&New&Stable&High&Warm0&_&Exp).
split.
2:{ intros Offs Rows.
refine(YhlB s t bs tx msg fence first owns row dst key value ret(proj1 Sc)Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold Yj;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&Fp&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,Yo s h ->Ybd s h r ->Yj s msg 152=Word(Yx r) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a)by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(YhkP t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YB;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Yki|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yj s msg 152=Word(Yx r))in Sl.
assert(E:tab=Yx r).
{ unfold Yj in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YZ r(Yx r)88)by(left;auto).
pose proof(YP4 s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YB;rewrite Yq by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End QckE.
Module QckF.
Import Qd6 QckE QcDp QcDo QcD7 QjH QcCi QgU QCc Qb8R QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem YitR(s t:S) (next cnt:word 64):mapped s ->YH ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns log YJ ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true ->
(forall hp,Yo s hp ->w2n hp<=w2n next/\w2n next<=w2n Yz/\YQ4 s t hp next log) ->L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow(Lay& (Sc&Ix) &Tb&Wt).
assert(JHi:w2n log+YJ<=w2n tx)by lia.
pose proof Tb as(hp&a0&b0&H&Alh&Cap&Grp).
destruct(Grow hp H)as(Lo1&Hi1&Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yva _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yo t next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+YJ<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n Yz)by lia.
destruct(YhlH s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log YJ
Lay Ix Ms H Ht Al Span(fun old fresh warm _ _ _ G0 a C=>YhlI s bs tx msg fence first hp log YJ owns old fresh warm RT OwnLog JLo JHi H G0 a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split;[exact Lt|split;[exact(conj(Yeg t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+YJ<=w2n a)by(intros ax Wax;lia).
exact(YuJ s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(Yuv s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA&_)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Inside;apply Band;lia.
+subst a;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End QckF.
Module QckG.
Import QckD Qci5 Q2a QcDm QiI Qn1 Q7g QckF Qdz QbKy Qd6 QckE QcDp QcDo QcD7 QjH QcCi QgU QCc QcDl QZX QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x/\YcV x tx).
Lemma code_48_set(s t:S)dst key val ret:mapped s ->(forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->Yb6 32 owns key ->Yj s tx 48=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run((Ls&Data) &Rs).
pose proof Ls as(LayS& (Sc&Ix) &_).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(YhlA s tx row48 dst Rs(or_intror eq_refl)Slot)as Strong.
pose proof(YitQ start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia)Strong Slot Q T K V Run Ls)as(Lt&NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Y7 s bs tx msg fence first R ->Y7 t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(Yij s bs tx msg fence first owns R(proj1 Sc)RT)as Full.
assert(QR:Yb6 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&O&Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(Yhl9 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia)Strong Slot(proj1 Q) (proj2 QR)T K V Run)as(_&_&New&_).
exact(YdY t bs tx msg fence first _ R(fun b len O=>or_intror O)New). }
split;[split;[exact Lt|]|exact(NextRows(or_intror eq_refl)Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some false)row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc((RT&_) &_);destruct Lt as(_& ((_&Cat) &Sep) &_).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.
Theorem loop_code_publish(root:prog 64)(entry s t:S)dst key val rv:mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->YH ev ->YbO bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Ybt s log ->Yb6 32 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Yj s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link(J&Cap)Q Tab K0 Value Slot Run((Init&Data) &Rows).
pose proof Geo as(Before&JB&BA&AT&FloorLo).
pose proof Init as(_& (R&_) &_).
pose proof(proj1 R)as(h&os&fs&ws0&H&_&Max&BL&TL&MF&Ff&Fh&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YDE root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:Yj en tx 48=Word dst).
{ unfold Yj;rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yo s q ->w2n q<=w2n top/\w2n top<=w2n Yz/\YQ4 s en q top log).
{ intros q Hq;rewrite(Yva _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YitR start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply Yki)ltac:(lia)Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data(proj1(proj2 Mid)))as(MidData&Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia)Link Q Field T K V Exec(conj(conj Mid MidData)(Rnext Rows)))as(Last&Rd).
split;[|change(YcV(Yl t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto)Ord Fr fin t(YQ _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End QckG.
Module QckH.
Import QaQ Qcjv QZR QSy Qck4 Qaz QgJ Qcjk QkZ Qck8 QaW.
Import QbIy SiteTracker QaU QbF QfJ.
Import QckC QckG QbEB QtK QcCo QcCj QpQ QdT QaV Qdz QaA Qar QiI QJ QU QbP Qcjr QcD0 Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Qck9 Q6C QHM QbiT QdB Qb3 Qne Qag Qax Qjn Q19 QG Qac.
Import lemmas.
Local Abbreviation root:=(Yi guestFn_set_code).
Import QckA QckB QiI Qbo.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct call ->reached Yct call YiA hs ->Ya hs(strlit "authority")key ->Yb6 20 owns key ->lreach YiA hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->YH child ->(forall a len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbO bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Yct call(Yi guestFn_jset)x ->Ybt x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yi guestFn_get_account \/p=Yi guestFn_modify_state_commit) ->reached Yct call p x ->Ya x(strlit "addr")key ->Yb6 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->YcV x tx ->(live R y/\YcV y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->YcV s tx ->(live owns t/\YcV t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfX9 call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(Yhjk hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcD u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbN _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Yki)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiJ en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaO _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End QckH.
Module QckI.
Import Q2a QcDe Qn1 Q7g QckF Qdz QbKy Qd6 QckE QcDp QcDo QcD7 QjH QcCi QgU QCc Qb8R QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yi guestFn_jset).
Lemma YitS s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yo t h)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yyd s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(YuJ s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
Qed.
Theorem YitT(entry s t:S)key rv:mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->YH ev ->YbO bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yj head msg 152=Word tab ->Ybt s log ->commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->L s ->L t/\(YcV s tx ->YcV t tx).
Proof.
intros M At Addr Q Base Fr(Before&JB&BA&AT&FloorLo)PB MT TW Ord Link(J&Cap) (Storage&hp&H&Account)Run Init.
pose proof Init as(_& (R&_) &_).
assert(After:w2n log+YJ<=w2n tx)by lia.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
destruct(YyK entry s tx(proj1 M)At Ts)as(dst&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yx8 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YDE commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(YerR s en bs tx msg fence first owns h log h(proj1 R)H Jown After(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte(fun a Hi=>Write a(or_introl Hi)))as(Empty&Ready).
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:Yeoh en YvG dst).
{ apply(Yeol en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as<-;lia. }
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yo s q ->w2n q<=w2n top/\w2n top<=w2n Yz/\YQ4 s en q top log).
{ intros q Hq;rewrite(Yva _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YitR start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply Yki)Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(YitQ start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin YvG dst key val v Me Fr Base PB ltac:(lia)Link Member ltac:(vm_compute;intuition discriminate)ltac:(unfold YvG;cbn;lia)Strong Field Q T K V Exec Mid)as(Last&NextRows).
split.
2:{ intros Rs;change(YcV(Yl t)tx);rewrite End.
apply(NextRows(or_introl eq_refl)).
refine(Yhl0 s en bs tx msg fence first owns log YJ h top(proj1 R)Jown After ltac:(lia)Rs H Top(proj1 Span)Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(YitS fin t ltac:(apply Base;left;right;auto)Ord(YQ _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End QckI.
Module QckJ.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import QAX Qci1 QCK QeJ QfG Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA u msg).
Theorem loop_commit_data input ctxt s0 k lower(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start commit s ->lower<=clock t ->Ybt s log ->mapped s ->Ya s(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbO bs tx log bo arr floor ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run((Sc&Ix) &Cache&Rows&Link& (src&From&Src) &dst&To&Dst)End.
assert(Reg:Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time(or_introl(conj eq_refl Names))M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next&_&CT).
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL&LB&BA&AT&AF).
destruct Names as(J&Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len/\YB b len a).
{ intros a[->|Cases].
- left;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold YB;destruct Cases as[->| ->];rewrite Yq by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfsP s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap Reg Rows Run)as(_&_&Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold Yj;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold Yj;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End QckJ.
Module QckK.
Import Qcjv Qck8 Qcjk QFt QFQ QaW Q2a QckI QckJ QKZ Q7g Qn1 QTJ QZi QCI QWn QckF Qdz QbKy Qd6 QckE QcDp QcDo QcD7 QjH QcCi QgU QCc Qb8R QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->Ybt en log ->mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbO bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yj head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(YcV en tx ->YcV t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(YcV en tx ->YcV x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YitS start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YDo s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YU0 s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(YZX en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YPy u v value Mu(Y8Q u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym9 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YitT start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyK en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yx8 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns YvG dst key val value
Mu _ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(Yeri en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YQ _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End QckK.
Module QckL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QZ QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN Qait.
Import Parameters.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yi guestFn_increment_nonce).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y50:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YA8 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YCn a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YA8 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YCn a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Import Qa2 QbI QaO.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YitU {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u v,Yl v=Yl u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->Yl en=Yl s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yo pre hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Y50 in Run.
destruct(YRv _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y50;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(QbI.Yd2 _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt eq_refl Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaD nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydd2 before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&_&Frame&HighCopy).
destruct(YaD nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaD nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Ypj in End;subst finish.
destruct(Yc5 updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yaj updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybi _ nonce_store eq_refl _ _ _ Store Logic.I),
(Ybi(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybi _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yz=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yo;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbI key _(Ybx key 5)nonce_copy(Check key In)before copied None(YP _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yl saved=Yl last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.
Theorem YitV {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u v,Yl v=Yl u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yo pre hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(YitU s t ret R Post Map Initial Same ReturnFrame(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QckL.
Module QckM.
Import Qcjv QSy Qcjk QkZ Qcju Q2a QcCy QRh Qbo QckL Qcjr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QrE Q9l Qbe Qah Qac QOv Qao QaV Qa2 Qag ProtectedGlobal Qb3h QxK QaM QdT Qb0I Qam.
Import Qcy Qbn Qgg Qyd.
Import QTE Qb3i QAX QcCR Qci3 Qchx QG Qap QY QZ Qbg QcR Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QCc QbKG Q7g QVw QM3.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcV u tx).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yi guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yi guestFn_increment_nonce)s(Yi f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yi f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YBj ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YitV s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YQ _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA y msg).
{ exact(YGC sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YlQ sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YFm sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuJ sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yuv sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu8 sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End QckM.
Module QckN.
Import QcTn Qcia Qayc Qd6 Qaq QaW Qb9.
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
Import Qb1 QY QNT QNb QZ QaD QtH QkZ QMn QQe QN Qaq Qas QaQ Qae QaW Qcu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QHN Qbo QaR Qwh QRh.
Import Qb0B Qb8H Qa9 QaH Qbq QM5 Q0z Qtn.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yo e hp ->Yo site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YisH e site bs tx msg owns ->w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->Yei tx log e ->Ypb e tx fence ->Yei tx log site/\Ypb site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key(Links&OldJournal)St.
pose proof Group as(h&old&fresh&warm&Layout).
pose proof Layout as(Ptr&_&_&BT&TF&FM&MF&FH&B0&T0&Block&Tr&Warm&Gr&_).
pose proof(YlQ e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(Yit4 e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(YiPr e site bs tx msg fence first hp top old fresh warm owns
Layout _ Last Grow(eq_trans Bs B0) (eq_trans Ts T0)D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r&b&len&I&Seg&Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yj site(Yg2 log i)off=Yj e(Yg2 log i)off).
{ intros i off Lt Fit.
destruct(Yx5 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeZm e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YB0 e hp r b len T Seg)as(L&_&Upper).
destruct(YWG off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybn e tx _ _ spec Tr Tin)as(xs&q&ys&Eq& (Dom&Field) &_).
assert(Slot:Yan e tx(record_offset spec)(Yx r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 e hp hp q r Rq(proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QckN.
Module QckO.
Import QckN Qcjv Qa2 QkZ QaD Qag Qcju Q2a QcCy QRh QU Qcjs QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import SourceSemantics Parameters.
Import QCc Q9n QbIZ QbIY QeJ Qn1 QfG Qjn QGM QbQ QZ Qae Qad Qbg.
Import QpQ SiteTracker QM3 Q7g.
Import QbKG QAX Qci3 Qchx Qap QbY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjr QbIy QcCj QcCJ Q1u Qd0.
Import Qcjo Qcia QcCx QnQ QvB Qag Qij Qci QaR QeJ Qa9 QiI.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Ygk head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->Yo head initial ->w2n initial<=w2n Yz ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yz<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in
live entry/\YcV entry tx ->cache_below entry written ->
(live t/\YcV t tx) /\cache_below t written/\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhjt head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhjr head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yi guestFn_htab_set)in Id;subst body.
destruct(YcNj _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YoX _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yuv entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yar _ _(proj1 ws_pointer_after_init)(Yi guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbI journal_key _(Ybx journal_key 10)(Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YisJ entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QckO.
Module QckP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q1W QcN QaR QWY Qb3m QSn QdB QaA QbF Qar Qab QQ Qgg Qc6 QvC Qa9 QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qae Qaq QaH Qah QdT Qam QwG QcR Qb3I Qyd Qiw Qcl Qax QwY Qb3n QcCZ Q9l QdN QgI.
Open Scope N_scope.
Import QcCa Qas2 QjO Qnq Qci Qcjv QcCJ Qga.
Local Opaque evaluate Yh guestAst.
Local Definition YitW:=match Yi guestFn_validate_authorization_checks with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:forallb(YaG Ye7S code_member)(functions guestAst)=true/\
excludes_site Ye7S code_member YitW=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YitX {F} root(s u:state 64 F)field key:YhjM root ->code s=Yh ->Ya s(strlit "addr")key ->reached root s(YkA field)u ->Ya u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(YaU _ _(proj1 deploy_reads_only)root s _ _ C
ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
refine(Yepu root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact deploy_read_path|vm_compute;reflexivity])Addr _ u Visit _).
destruct field;first[reflexivity|discriminate Allowed].
Qed.
Local Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u ->
(q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma YitY {F}(s u:state 64 F)field key:code s=Yh ->Ya s(strlit "authority")key ->field<>transaction_code ->reached(Yi guestFn_validate_authorization_checks)s(YkA field)u ->Ya u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]YitW)s(YkA field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p&x&Step&Rest)];[discriminate Bad|].
pose proof(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>destruct(Ydl s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)as(a& -> &V&K)end.
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(YitX _ _ _ field key(or_intror(or_introl eq_refl))Cx K Rest).
- pose proof(YaU _ _(proj1 tail_only_code)_ _ _ _ Cx(proj2 tail_only_code)Rest)as E.
destruct field;first[discriminate E|contradiction].
Qed.
Definition YitZ f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".
Theorem Yita {F}(s u:state 64 F)f field:YJg f=true ->List.In f loop_readers ->code s=Yh ->reached(bodyof f)s(YkA field)u ->field<>transaction_code ->f<>strlit "get_code" /\forall key,Ya s(YitZ f)key ->Ya u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(YitY s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(YitX(Yi guestFn_account_exists)s u field key(or_intror(or_intror(or_intror eq_refl)))C A Visit)].
- split;[discriminate|intros key A;exact(YitX(Yi guestFn_get_pre_state_account)s u field key(or_intror(or_intror(or_introl eq_refl)))C A Visit)].
- pose proof(YaU _ _(proj1 code_set_sites_checked)_ _ _ _ C(proj2 code_set_sites_checked)Visit)as E.
destruct field;first[discriminate E|contradiction].
Qed.
Import Qb6.
End QckP.
Module QckQ.
Import QO0 QRu SiteTracker Qbg QpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q1W QcN QaR QWY Qb3m QSn QdB QaA QbF Qar Qab QQ Qgg Qc6 QvC Qa9 QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qae Qaq QaH Qah QdT Qam QwG QcR Qb3I Qyd Qiw Qcl Qax QwY Qb3n QcCZ Q9l QdN QgI.
Open Scope N_scope.
Import QcCa Qas2 QjO Qnq Qci Qcjv QcCJ Qga.
Local Opaque evaluate Yh guestAst.
Import QckP Qnq Qd0 QOe QcCn QiI Qbu.
Local Example loop_authority_arguments:allcalls(strlit "account_exists")Ygk=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")Ygk=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End QckQ.
Module QckR.
Import Qcju Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Theorem cache_recovery_step input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child in
live entry/\YcV entry tx ->live t/\YcV t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YbN _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YitH input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ykx)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YO1 _ _ _ _ Re)(Yae _ _ _ D)).
pose proof(Yuv entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yx(auth_row written a0))with written in L;lia. }
destruct(YflD entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZt o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfwQ entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlQ entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(YfwT entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWM entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yeg t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhjx entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuJ entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(Y2P child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(YlQ _ digits d Hp Hd)as ->;lia. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YUd entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqq t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End QckR.
Module QckS.
Import Qcju Q2a QcD2 Qcjr QcD0 Qcjq QqS QckR QbiS QbIc QbEL Q18 QdB QaR Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Theorem cache_authority_seed input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt rv(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child in
live entry/\YcV entry tx ->exists key,Yo entry key/\rv=ValWord key/\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child owns(fun p len=>p=key/\len=24)t/\
YcV t tx/\Y7 t bs tx msg fence first(Yj3 owns key) /\
Yb6 20(Yj3 owns key)key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as(Final&RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YbN _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&oldb&H&Al&Cap&Grp).
destruct(YitH input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low&High&World).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ykx)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YO1 _ _ _ _ Re)(Yae _ _ _ D)).
pose proof(Yuv entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yx(auth_row written a0))with written in L;lia. }
destruct(YflD entry t hp(Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run(YZt(Some(panSem.Return rv))I))as(top&Ht&At&Sp1&Sp2).
pose proof(YfwQ entry t _(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlQ entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(YfY5 entry t hp rv Me H Al Cap Run Nz)as(Erv&Hz&B1&B2).
pose proof(YlQ _ top(Yab hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(YfY0 start entry t rv M(Yae _ _ _ D)Re Run Nz)as(gate&key2&_&Ek&_&_&_&_&_&Words).
rewrite Erv in Ek;injection Ek as<-.
assert(Ex:Yfqd written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(Yfqh written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(YlQ entry h hp Ph H)in Ready.
destruct(Yde entry hp row b0 len Ready Seg)as(_&Le);unfold YV;right;exact Le. }
destruct(Yhjv entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWM entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&_).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(YgrO entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End QckS.
Module QckT.
Import Qcjv Qcjx QcjZ Qcjk QgJ Qaz QaW QaQ Qcju Q2a QcD2 Qcjq QqS Qcjr QiI QbF QU Qao QckR QbiS QbIc QbEL Q18 QdB QaR Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Q1u QckS QRu QbMH QaB QIw Qnq Qck0 QaA Qar Qyd Qc6 Qgg.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YlT x ->QJ.entry_call x(strlit "recover_authority")[Ysy]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child in(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->Yj head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->live x/\YcV x tx ->exists key,rv=ValWord key/\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Yj3 owns key)written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child owns(fun p len=>p=key/\len=24)t/\YcV t tx/\Yb6 20(Yj3 owns key)key/\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YlT(strlit "recover_authority")[Ysy])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yy y=Yy s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YlT child[Ysy]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YQ _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YQ _ _ _ _ Run Mx).
destruct(Ydl u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(YfwI call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaD _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YQG warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YAl call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(Yj3 owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(Yzp z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Yj3 owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YQ _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YBj fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YlT[Ysy]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End QckT.
Module QckU.
Import QZR QSy QHN QM5 QaD QkZ Qgc Qcju Q2a QcCy QcD2 QcDe QcD0 Qcjq QqS Qcjr QOe QYQ Qa2 Qav Qaj QbMM Qe9 Qah Qno Qc7 Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QDp Qb3p QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE Q9l QOv QdN Qbu Qb3o QZi QTJ Qas Qa3.
Local Opaque evaluate Yh guestAst.
Import QcGE QZi QbKy QcGF.
Import QAX QCK Qchv Qb9M Qb3O Qa6 Qga QbI0 QaF3 Qe2 Qdj Qap Qad QcGe Qb3o QdX Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Qcjt QZ9 QHU QO0 QCc QM3 Qcjv.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->opened_child_layout after child ->reached Yay after YaY depth ->Yy depth=Yy after ->reached YaY depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaX r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in
live entry/\YcV entry tx ->(live t/\YcV t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yei tx log entry ->Ypb entry tx fence ->Yei tx log t/\Ypb t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y2B entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yuv entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlQ entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yay after msg packet after_block_read entry w D Origin(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yay after msg packet after_block_read entry pl D Origin(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y4N input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yhw after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbI key _(Ybx key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yar _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjW entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key YqG)(functions guestAst)=true/\
keeps_key journal_key YqG after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yar _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YE9 _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y24 depth entry _(YP _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ye0g input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhjv entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWM entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yeg t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhjx entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuJ entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yay after msg packet after_block_read entry a D Origin(Yn _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y2P child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YUd entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqq t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End QckU.
Module QckV.
Import QHN QM5 QSy Qcjk QaD QkZ Qaz QZR Qcju Q2a QcCy QcD2 QcDe QcDR Qcjq QqS Qcjr Qag Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaW Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qap Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci9 Qcjt Qcjv QcCV QCc QM3 QRh QjH QVw QYQ Q7g QtK QOe.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex u/\YcV u tx).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlQ s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply YlR;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(Yhkf s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>YhjF s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhl0 s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(YuJ s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yuv s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call(YkA tab)u ->YN(YkA tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->reached Yct origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydm Yct=true)
(Yn _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjw en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog
_ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Yki.
- intros;apply W;lia.
Qed.
End Storage.
End QckV.
Module QckW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qabv Qeg Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qa2.
Import QzP Qb3H QbJt QFj QEF QbJs QbJv Qgg Qyd Qb3R QdX Qan QgK Qcy QDD Qaz QTE QaF QbJw QacF QQN QHU Qi0 Qam Qga QrE QBc QJs QJx QbJx QYQ QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 Qbu QLF QbJz QbJy QbK1 QLi Qt4 Qb3I QbF Qap QO0 QGM Q6O QVw QtK QbQ Qjn Qjz Qbn QcY QOe QbKG QCc Q9n QCM Qbt Qag QM3 QcD0 QcD1 Qtn Q2a QcCy QcD2 QcD6 QcDG QcDH.
Open Scope N_scope.
 
Lemma Yitb frame msg tab pl bo a i:YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->Yiy pl bo a \/Yig frame msg tab a ->List.In i[64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros(Lo&Hi&Al)Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192/\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(Yq frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in EQ by(unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite Yq in EQ by(unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yitc {F}{Ex:word 64->N->Prop}(x head t:state 64 F)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:let bytes:=w2n packet_end-w2n packet in
let layout:=fun s=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in
let call:=set_locals ls(dec_clock x)in
let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg) /\
Yip u written second/\forall a,Yiy pl bo a \/Yig frame msg tab a ->memory u a=memory head a in
mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->Yo4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->layout call/\live call ->layout t/\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(Layout&Gr&Pair&Words).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_).
pose proof(Yeq1 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yg3 body call a(proj1 M)(YRB x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout(proj2 Gr)M Ptr Top A(conj(N.le_refl _)Cap)_ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(Yep1 call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top A(conj(N.le_refl _)Cap)
(fun k InK=>G k(or_intror InK))D B(fun a Bound _=>Low a Bound)).
- split;[exact(YuJ call t written second hp hp Pair Ptr Top A(conj(N.le_refl _)Cap)D B(fun a _ H=>Low a H)Order)|].
intros a At;rewrite<- (Words a At);apply Word;intros i;exact(Yitb _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End QckW.
Module QckX.
Import QZR QSy QHN QM5 QaD QkZ Qgc Qcju Q2a QcCy QRh QckW Qcjq QqS Qcjr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP Qb3H QbJt QFj QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbJs QbJv Qgg Qyd Qb3R QdX Qan QgK Qcy QDD Qaz QTE QaF QbJw QacF QQN QHU Qi0 Qam Qga QrE QBc QJs QJx QbJx QYQ QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 Qbu QLF QbJz QbJy QbK1 QLi Qt4 Qb3I QbF Qap QO0 QGM Q6O QVw QtK QbQ Qjn Qjz Qbn QcY.
Import QOe QbKG QCc Q9n.
Import QCM Qbt Qag.
Import Qcjt QAX Qchx Qci3 QbQW Qbe Qi6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yo4 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qi6.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbV 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yo4 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yaj x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yh(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yaj x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig frame msg tab a)frame addresses Ex in
mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->Yo4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\YcV call tx ->(live t/\YcV t tx) /\
(w2n log+YJ<=w2n tx ->Yei tx log call ->Ypb call tx fence ->Yei tx log t/\Ypb t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yiy pl bo a \/Yig frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(Yitc x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeq1 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yg3 body call a(proj1 M)(YRB x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(YFm call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(Yu8 call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YYc frame Fr).
Qed.
End QckX.
Module QckY.
Import Qcjg Qcji QOe QO0 QGM Q6O QVw QtK QbQ Qjn Qbn QcY Qac QdX Qan Qcjh QgF QaR QaM Qai Qic QQN QLF Qt4 QYQ Qky QbJx QciC Qbg QzP QLi QR3 QEF QDD QS4 Qgg QdB Qci8 Qyd Qci9 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse Qci2 Qdz.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition cache_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start Yct call ->Yy call=Yy after ->
(exists depth,reached Yay after YaY depth/\Yy depth=Yy after/\reached YaY depth Yct call) ->YF call frame ->Yys after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YAG head Yml written 20 24 second ->YxJ head second upper 20 24 ->Data frame head ->YRL call head written ->reached Yct call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaX r ->lower<=clock last ->Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\forall a,Yig frame msg tab a ->memory last a=memory head a.
Theorem dispatch_from_cache_loop(after:S)frame:mapped start ->reached QG.entry_call start Yay after ->YH frame ->YrP after msg bs ->YNu after msg stop ->Ydf after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->cache_authorization_loop after frame ->initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfpq depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yy call=Yy after)by exact Copy.
assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)))by(vm_compute;reflexivity).
pose proof(YbN YaY depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y6X=Some(ValWord msg)).
{ apply(YeI call frame 112 msg Active(Ycg call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YrP call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydy raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yfl6 call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)).
{ unfold Yj in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final&Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region(YQ _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as<-.
destruct Fg as(_&_&_&_&Before).
destruct(proj1(proj1(proj1 Live)))as(hp&os&fs&wm&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal(@memory _ _)End:memory y=memory last),(Words a Hit).
apply Before;exact(Y2P frame msg tab written pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End QckY.
Module QckZ.
Import Qcl QbF QU Qao QckR QbiS QbIc QbEL Q18 QdB QaR Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Q1u QckS QRu QbMH QaB QIw Qnq Qck0 QaA Qar Qyd Qc6 Qgg.
Import QcCL QbJ3 SiteTracker QaT Qhv QbJ4.
Local Definition Yitd(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks")
|panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks")
|_=>false end.
Local Example check_parent:collect_sites(Yi4 Yitd)YlT=[Seq YP6 Y47].
Proof. vm_compute;reflexivity. Qed.
Theorem Yite {F}(sc u:state 64 F)q args:lreach YlT sc q u ->YN q(strlit "validate_authorization_checks")args ->args=[Ysy;Var Local(strlit "rec")] /\
exists p ls rt rv z b loc sh v t,QJ.entry_call sc(strlit "recover_authority")[Ysy]p ls rt/\
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach YlT sc YP6 w/\
QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh/\
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:Yitd q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0087.QbJ3.Yfmv Yitd YlT sc q u _ eq_refl check_parent Path Mark)as(w&Prefix&Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_<-];split;[reflexivity|].
assert(At:lreach YlT sc YP6 w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(Yhiy sc w YP6[Var Local(strlit "rec")]At(conj eq_refl eq_refl))as(ls&p&rt&rv&z&E&Run&W&_&Nz).
match goal with H:evaluate(YP6,_)=(None,_)|-_=>destruct(call_none _ _ _ _ H)as(b&loc&sh&v&t&En&Eval&EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End QckZ.
Module Qcka.
Import panProps.
Import Qbe QcD.
Import QO0 QRu SiteTracker Qbg QpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q1W QcN QaR QWY Qb3m QSn QdB QaA QbF Qar Qab QQ Qgg Qc6 QvC Qa9 QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qae Qaq QaH Qah QdT Qam QwG QcR Qb3I Qyd Qiw Qcl Qax QwY Qb3n QcCZ Q9l QdN QgI.
Open Scope N_scope.
Import QcCa Qas2 QjO Qnq Qci Qcjv QcCJ Qga.
Local Opaque evaluate Yh guestAst.
Import QckP Qnq Qd0 QOe QcCn QiI Qbu.
Local Example loop_authority_arguments:allcalls(strlit "account_exists")Ygk=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")Ygk=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yitf {F}(head u:state 64 F)q f xs b ls rt key:
(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->mapped u ->lreach Ygk head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->Ya u(strlit "authority")key ->Ya(set_locals ls(dec_clock u))(YitZ f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(YfF f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1&A2);destruct getter_lookups as(L1&L2).
unfold Ya in Auth.
destruct Which as[->| ->].
+rewrite A1 in InA;destruct InA as[<-|[]].
destruct(Ydl u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as<-;exact K.
+rewrite A2 in InA;destruct InA as[<-|[]].
destruct(Ydl u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as<-;exact K.
Qed.
Import QcCM QcCL QbKo Q1u QckZ QbIc Qah QcCJ Qbn QaU QbIy QaV QpQ QaC Qnq.
Theorem Yitg {F}(head s t:state 64 F)o lower(P:state 64 F->Prop):mapped s ->lreach Ygk head YlT s ->evaluate(YlT,s)=(o,t) ->YaX o ->lower<=clock t ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach Ygk head q u ->lreach YlT s q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->P call ->P t) ->
(forall ls1 body1 rt1 rv z b ls rt o' t',QJ.entry_call s(strlit "recover_authority")[Ysy]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals s)z)in(exists q,lreach YlT s q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(YEt YlT s P Ylr Yfrx M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z Mx(Ydq no_reads Yhb q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here En)as Whole.
pose proof(YaO _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(Yp0 _ _ _ _ _ _ Lc Path)as Lq.
destruct(Yhiz f Write)as[-> |[-> | ->]].
+exact(Writer q(strlit "recover_authority")xs x body ls rt o0 z(or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+destruct(Yhiy s x q xs Path Here)as(ls1&body1&rt1&rv&z1&Enr&Er& -> & -> &Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+exact(Writer q(strlit "validate_authorization_checks")xs x body ls rt o0 z(or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.
Theorem Yith {F}(sc u:state 64 F)q args fn ll shape(owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):mapped u ->lreach YlT sc q u ->YN q(strlit "validate_authorization_checks")args ->QJ.entry_call u(strlit "validate_authorization_checks")args fn ll shape ->
(forall key x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) ->
(forall p ls rt rv z b loc sh v t,QJ.entry_call sc(strlit "recover_authority")[Ysy]p ls rt ->evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach YlT sc YP6 w ->QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->exists key,rv=ValWord key/\P key t/\
Yb6 20(Yj3 owns key)key) ->let entry:=set_locals ll(dec_clock u)in
exists key,Ya u(strlit "rec")key/\Ya entry(strlit "authority")key/\
P key entry/\Yb6 20(Yj3 owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(Yite sc u q args Path Here)as(-> &p&ls&rt&rv&z&b&loc&sh&v&t&Enr&Er&Nz&At&En&Run&EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key&Erv&Pt&Q).
assert(Fv:FLOOKUP Yh(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yi guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(Ydl u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg&_&A&K).
assert(Rec:Ya u(strlit "rec")key).
{ unfold Ya;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold Ya in Rec;rewrite Rec in A;injection A as<-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End Qcka.
Module Qckb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU Qor Qalg Qci QcA Qeq SiteTracker Qd0 QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.
Import QO0 QaN QtI QbIx Qam Qao QpQ.
Import QbIy QaC Qa0 Qjn QUS Qqo QtW QT QQ Qab QN QZ Qac QbEL Q18 Qb3 Qaq.
Import SourceSemantics Parameters.
Import Q1u Qah Qbu QaV Qnq QY Qao.
Open Scope N_scope.
 
Theorem Yiti {F}(s t:state 64 F)key0:mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YC7,s)=(None,t) ->Ya t(strlit "authority")key0 ->key0<>n2w 0 ->lreach YC7 s YlT s/\
exists check fn ll shape ok y,lreach YlT s Y47 check/\
QJ.entry_call check(strlit "validate_authorization_checks")[Ysy;Var Local(strlit "rec")]fn ll shape/\
Ya check(strlit "rec")key0/\
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\
Yy t=Yy y/\memaddrs t=memaddrs y/\be t=be y/\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A&B&C&Dd&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(Yfmf _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(Yfmf _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YC7 s YlT s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YIk _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(Yhf _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "recover_authority")=Some([(strlit "auth",One)],(Ykx,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:QJ.entry_call s(strlit "recover_authority")[Ysy]Ykx ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Tail0.
unfold Ya in Chosen;rewrite YelE in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(Yfmf _ _ _ _ Tail Diff2)as(Edge3&Sequence).
destruct(YLq _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeJ kk(YP6,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(YIk _ _ _ _ _ check _ Checked)as Tick2.
destruct(Yhf _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&Args2&Look2&RunV&Accept& ->).
rewrite YelE in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(Yfmf _ _ _ _ Accept Diff3)as(_&Assign).
pose proof Assign as Assign0.
destruct(Ya3q _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach YlT s Yfmd mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold Ya;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(Yac _ _ _ _ At))as Mm.
pose proof(YQ _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(YQ _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm&_&Bfm&_).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End Qckb.
Module Qckc.
Import Qckb QbIc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU Qor Qalg Qci QcA Qeq SiteTracker Qd0 QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.
Import QO0 QaN QtI QbIx Qam Qao QpQ.
Import QbIy QaC Qa0 Qjn QUS Qqo QtW QT QQ Qab QN QZ Qac QbEL Q18 Qb3 Qaq.
Import SourceSemantics Parameters.
Import Q1u Qah Qbu QaV Qnq QY Qao.
Open Scope N_scope.
Import QcCh QcCf QcCg Qbn QFr QaR QiI QdB.
Lemma Yitj {F} g body(s t:state 64 F)o:evaluate(If g body Skip,s)=(o,t) ->s=t \/lchild(If g body Skip)s body s/\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(YeSR _ _ _ _ _ _ Run)as[(w&V&E)|(_& ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.
 
Theorem Yitk {F}(head last:state 64 F)r(P:state 64 F->Prop)lower(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):mapped head ->evaluate(Ygk,head)=(r,last) ->YaX r ->lower<=clock last ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall s o t,lreach Ygk head YlT s ->evaluate(YlT,s)=(o,t) ->YaX o ->lower<=clock t ->P s ->P t) ->
(forall s check fn ll shape ok y key,lreach Ygk head YlT s ->P s ->lreach YlT s Y47 check ->QJ.entry_call check(strlit "validate_authorization_checks")[Ysy;Var Local(strlit "rec")]fn ll shape ->Ya check(strlit "rec")key ->key<>n2w 0 ->evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->Ext key y/\Yb6 20(Yj3 owns key)key) ->
(forall key s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) ->
(forall m key o y,lreach Ygk head YiA m ->Ya m(strlit "authority")key ->key<>n2w 0 ->Ext key m ->Yb6 20(Yj3 owns key)key ->evaluate(YiA,m)=(o,y) ->YaX o ->lower<=clock y ->P m ->P y) ->P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(YhjV head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_&_&_&_&Shape&_).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(YC7,s)=(z,m) ->YaX z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A&B&_).
rewrite A in E,Test;destruct(Yitj _ _ _ _ _ E)as[<-|(Edge&E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(Yitj _ _ _ _ _ E1)as[<-|(Edge2&E2)];[exact Ps|].
exact(Capture s z m(lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(Yhjb s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(YhjY head s(proj1 Mh)Lex)as Zero.
destruct(Yiti s m key Ms Zero Sel K Nz)as(At&check&fn&ll&shape&ok&v&Path&En&Rec&Eval&Eq&Dom&Byte&TimeV).
destruct(Post s check fn ll shape ok v key(Yp0 _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv&Q).
pose proof(path_mapped _ _ _ _ Ms(Yac _ _ _ _(Yp0 _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(YQ _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m YfmW=Some(ValWord(n2w 1))).
{ rewrite(YhjZ m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End Qckc.
Module Qckd.
Import Qcjv QSy Qcjk QkZ Qcju Q2a QcCy QRh Qcjs QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import SourceSemantics Parameters.
Import QCc Q9n QbIZ QbIY QeJ Qn1 QfG Qjn QGM QbQ QZ Qae Qad Qbg.
Import QpQ SiteTracker QM3 Q7g.
Import QbKG QAX Qci3 Qchx Qap QbY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjr QbIy QcCj QcCJ Q1u Qd0 QiI.
Local Example accepted_calls:allcalls(strlit "recover_authority")YiA=[] /\
allcalls(strlit "validate_authorization_checks")YiA=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\
Yip s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\YcV u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start Ygk head ->lreach Ygk head YiA m ->evaluate(YiA,m)=(r,last) ->YaX r ->lower<=clock last ->
(forall q f xs u b ls rt o t,YJg f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach YiA m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YBj s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YJg f=true ->lreach YiA m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(YfF _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybom q=true ->lreach YiA m q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(Yfl9 start s q(proj1 M)(Yn _ _ _ _ _ _ Global(Yn _ _ _ _ _ _(Yac _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfl4 s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yac _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yuv s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ylx _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(YuJ s mid written second hp _ Pair H Top(Ylx _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YlQ s h0 hp H0 H)as Eq0;subst h0.
refine(YFm s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top(Ylx _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_
D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(Yu8 s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned
H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)
(Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yj;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yab hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach YiA m YT6 mid)by(exact(Yp0 _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEt YT6 mid Joint(fun _=>false)YitD Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yp0 _ _ _ _ _ _ At V)as Caller.
pose proof(Yac _ _ _ _ Caller)as VC.
pose proof(YbN _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaO _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(YitE f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YQ _ _ _ _ Pub Mm) (f_equal(@Yy _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Yhje m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Qckd.
Module Qcke.
Import QaD Qcjj Qcjx Qcjk QcjU QgJ Qck3 Qci4 Qcjn Qcju QckH Q2a QckK Qdz QdT QckM QcCo QcCa Qcjq QqS Qcjo QckO Qav QckQ QcCt Qcjr QckP Qci QiI QcCJ Q1u QckT Qck2 Qag Qa7 QckU Qyd Qcjv QckV Qbv QDD QaA Qar QhQ QckR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP Qb3H QbJt QFj QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbJs QbJv Qb3R QgK Qcy QTE QaF QbJw QacF QHU QBc QJs QJx QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 QbJz QbJy QbK1 Qb3I QbF Qap.
Import QbKG QCc Q9n QCM.
Import QbKp QbIe QbIf Qas Qaq Q18 QbKE SiteTracker QM3 QbKF QL8 QHb.
Import QckX Qcjt QckY Qcjg Qcji QOe QO0 QGM Q6O QVw QtK QbQ Qjn Qbn QcY Qac QdX Qan Qcjh QgF QaR QaM Qai Qic QQN QLF Qt4 QYQ Qky QbJx QciC Qbg QzP QLi QR3 QEF QDD QS4 Qgg QdB Qci8 Qyd Qci9 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse Qci2 Qdz.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap QckZ QRu QbIc QdB Qnq QcCL QbJ4 QeJ.
Import Qcka Qckc Qckd QbIy QcCn Qd0 SiteTracker QCc QO0 QpQ.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start Yct call ->Yy call=Yy after ->
(exists depth,reached Yay after YaY depth/\Yy depth=Yy after/\reached YaY depth Yct call) ->YF call frame ->Yys after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YAG head Yml written 20 24 second ->YxJ head second upper 20 24 ->Data frame head ->YRL call head written ->reached Yct call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaX r ->lower<=clock last ->Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,Yig frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->YhA start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower Yay after msg packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start Yay after ->opened_child_layout after frame ->YrP after msg bs ->YNu after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\
YbA after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yay after p x ->Ybt x log) ->YcV after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbg.reached_byte_order _ _ _ _ Global),(Qbg.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yyd after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(Yfqa call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(Yfqf written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Y9n head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yz<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y2P frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yay after msg packet Yay after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\YcV x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yj3 owns key)hp second watch frame owns(Extra key)x/\YcV x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Yj3 owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YBj x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yj3 owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach Ygk head YlT sc ->QJ.entry_call sc(strlit "recover_authority")[Ysy]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach YlT sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key/\
Ext key t' /\Yb6 20(Yj3 owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YBj x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(YitA after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Y9n head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(YdY y bs tx msg fence first(Yj3 owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yj3 owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->reached Yct call b entry ->mapped entry ->
(forall field x,reached b entry(YkA field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yb6 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydm Yct=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Yb6 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(YkA ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=Yj3 owns selected in YJg f=true ->List.In f loop_readers ->lreach Ygk head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(YitZ f)key/\Yb6 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbN _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YkA field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yb6 20 R key).
{ intros field x Vis Ne.
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(Yita entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach Ygk head YlT sc ->P sc ->lreach YlT sc q u ->YN q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Yb6 20(Yj3 owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yp0 _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(Yith sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YP6 Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Yitk head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(Yitg head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y47 check[Ysy;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Yj3 owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yp0 _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(Yo4 f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiR _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(Yitf head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(Yhjo f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yi guestFn_get_account \/p=Yi guestFn_modify_state_commit) ->reached Yct call p x ->Ya x(strlit "addr")key ->Yb6 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->YcV x tx ->(live y0/\YcV y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YitX _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qav.Yae _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhjk m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yi guestFn_increment_nonce)in Id;subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcD u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaO _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiR _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qav.Yae _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Qcke.
Module Qckf.
Import Qgf QcfS.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb3 QY QaF Qcg QdB QcPp Qj3 QkG QkN Qct QN Qaq Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaR Qb6 QQO QOm.
Definition Yitl(s:state 64 HostMemory.HostMemory)bs tx msg fence first:=
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yj s msg 32=Word ptr) \/
(Yy7 s msg/\exists key extra,Yj s msg 32=Word key/\
Y7 s bs tx msg fence first extra/\Yb6 20 extra key).
Lemma Yitm(s:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns ->Yitl s bs tx msg fence first ->exists wider:word 64->N->Prop,Y7 s bs tx msg fence first wider/\
(forall b len,owns b len ->wider b len) /\
((exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yj s msg 32=Word ptr) \/
(exists key,Yj s msg 32=Word key/\aligned 3 key=true/\w2n msg+176<=w2n key/\Yb6 20 wider key)).
Proof.
intros R[Low|(Place&key&extra&Name&T&Q)].
- exists owns;auto.
- exists(fun b len=>owns b len \/extra b len).
split;[exact(Yij s bs tx msg fence first owns extra R T)|split;[auto|]].
destruct(Place key Name)as(A&L).
right;exists key;refine(conj Name(conj A(conj L(conj(proj1 Q)_)))).
intros a At;destruct(proj2 Q a At)as(b&len&Claim&Cell).
exists b,len;exact(conj(or_intror Claim)Cell).
Qed.
End Qckf.
Module Qckg.
Import QiT Qaf.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import QaJ Qvo QcJ QbJ QbZ Qxp Qa0.
Import FrameIterationWork QfN Qa1.
Import Qba Qde Qa3U.
Import QcW QbM QCW.
Import QmY Qamr QbpD Qbx Qcg QcM QaK Qaa QG QJ Qac Qiu.
Lemma Yitn {F}(s t:state 64 F)k:code s=Yh ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->clock t<clock s.
Proof.
intros C E W.
destruct(YahL _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YSx _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(YahM _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- pose proof(evaluate_clock _ _ _ _ Select)as Pre;change(clock mid<=clock s)in Pre.
assert(On:eval mid(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(YapB _ _ _ _ _ _ On Finish H)as(q&Selected&Q&_).
destruct(YSx _ _ _ _ _ Selected Q)as(u&a&rest&Skip&A&Remaining&R&_).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YSx _ _ _ _ _ Remaining R)as(z&c&d&Epi&Cost&Branch&U&_).
pose proof(Y2U _ _ _ _ _ Epi)as Pos.
destruct(YCf _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&last&g&Args&L&Run&G& -> &_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock mid-1)in Le.
pose proof(evaluate_clock _ _ _ _ Branch)as End;change(clock fin<=clock last)in End.
change(clock fin<clock s);lia.
- pose proof(evaluate_clock _ _ _ _ Finish)as End;change(clock fin<=clock u)in End.
pose proof(Y2U _ _ _ _ _ Call)as Pos;change(clock s<>0)in Pos.
destruct(YSh _ _ Call)as(byte&Byte).
destruct(Yha(Ybk(Ya0 s)pc)u _ n C Byte Call N)as(z&q&Q& [(rv&Run& -> &_)|(exn&l&Run&Handler&_)]).
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
change(clock fin<=clock z)in End;change(clock fin<clock s);lia.
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
pose proof(evaluate_clock _ _ _ _ Handler)as L;change(clock u<=clock z)in L.
change(clock fin<clock s);lia.
Qed.
Lemma Yito {F}(s t x:state 64 F)rv:code s=Yh ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Qbx.driver_prefix s x ->Yam Yap x=true ->clock t+2<=clock x.
Proof.
intros C E Prefix Guard.
destruct(YaL YI driver s)as(k&K).
destruct(YahW _ _ _ _ E K)as(fin&j&Trace&_).
destruct(Yh4N s fin x j Trace Prefix)as(n&T).
inversion T as[st Off|st y last h rest On Run Work More];subst.
- unfold Yam in Guard;rewrite Off in Guard;discriminate.
- pose proof(Yck s x Prefix)as At.
destruct(YeL x Guard)as(w&G&NZ&Tick).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G NZ Tick))as Inside.
pose proof(YBh _ _ _ _ Inside)as Clock;rewrite E,Run in Clock;cbn[snd]in Clock.
pose proof(Yitn _ _ _(YP _ _ C _ _ Inside)Run Work)as Lt.
change(clock y<clock x-1)in Lt;lia.
Qed.
End Qckg.
Module Qt1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnc QjD QgR QfP QnE Qdb QY FrameIterationWork Qba QaF Qaj QcM Qbx Qa1 QQ QaK Qcg Qai QaE QJ Qiu Qov QcPY QN QG Qat Q5Y Qau QT Qav QcYw QaM Qcw Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcjB QcjR Qse QcPY Qa8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qln QuZ Qad QaI.
Definition ordinary_range_debits(start:state 64 HostMemory.HostMemory)lower:=forall head x y,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yra head(clock y) ->YbS start x ->Y8 x ->forall base credit,YCm x base credit ->credit<=30000002 ->forall j,source_work YI YU(dec_clock x)=Some j ->YgG3(dec_clock x)y j ->YBa y base/\YEO x y credit.
Definition ordinary_range_roots(start:state 64 HostMemory.HostMemory)lower:=forall head,reached QG.entry_call start driver head ->lower<clock head ->YkE(Qcg.Yc0 head).
 
Import Qckg QrC Qaf.
 
Lemma ordinary_prefix_meter s(G:S->Prop)x cut:live_history G s x ->cut<clock x ->Yj5 s cut G ->forall Inv,Yj5 s(clock x-1)Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (Yibz G s x Hist z P ltac:(lia))).
Qed.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables(s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).
Definition ordinary_entries(s:S) :=forall x,live_history G s x ->Yam Yap x=true ->lower+1<clock x ->
(forall Inv,Yj5 s(clock x-1)Inv) ->Entry s x.
Theorem ordinary_meter_heads input ctxt s finish out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->reached QG.entry_call start driver s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->G s ->ordinary_entries s ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->YgDH x).
{ intros x(((hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_) &_) &_).
exists bs;split;[exact Bs|change(w2n Yz)with scratchStart in Hi;lia]. }
assert(Move:Yiek start s(lower+1)G(YbS start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:Yj5 s(lower+1)G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(Yito s finish x out(YP _ _(proj1 M)_ _ Root)RunDriver(YTH G s x Hist)Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x(lower+1)Hist ltac:(lia)Fuel)). }
intros last Past On End History.
pose proof(YaE _ _ _ _(Yck s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:Yra s(clock last-1)).
{ refine(Yiel input ctxt s0 k s(lower+1)G(clock last-1)D M Root _ _ Seed ltac:(lia)_ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(Yibz G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+destruct(Block s Live)as(w&WordAt&Small);exists w;exact(conj WordAt Small).
+exact(Block b(Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(YTI s _ G Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End Qt1.
Module Qckh.
Import Qab Qaa Qaj QaM QrA QcYa QcQz Qav QcM QbK Qac Qzt QlX QpG Q7p Qbx QcQ7 QON Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qar Qb5 Qhr QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF Qah QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 Qj3 QkG QkN QcN Qct QaR QN QhQ QG Qaz Qcu.
Import QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu Qkq Qbx QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW Qcb Qie QcVK QtC QZe Qid QeN QjT Qiq QJ QoR Qdt Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QfO QMv QbF QdY Qcv QcZJ QbV.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
 
Theorem Yitp input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->code start=Yh ->reached QG.entry_call start driver s ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->Y7 s bs tx msg fence first owns ->Yi5 s msg owns ->
(Yne(Yc0 s) ->YoC s bs msg(Yc0 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym2 owns s ->YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 s)) ->Yj5 s lower L ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->
(List.In(w2n op)Yfr ->Y8c bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->Ybc start pl ->Ygl start driver s ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->L s ->
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->G ep ->YiVj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) ->Yij4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower ->forall x,Qbx.driver_prefix s x ->Yam Yap x=true ->lower<=clock x ->live_history L s x/\L x.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch Nib Under SubR Init Inputs Restore.
pose proof Dispatch as Dispatch0;clear Dispatch.
assert(Dispatch:(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a(lower+1) ->L a ->
(List.In(w2n op)Yfr ->Y8c bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower))).
{ intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O.
exact(Dispatch0 a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ylz _ _ _ _ O)). }
assert(Map:mapped start)by exact(conj Code(YR _ _ _ D)).
pose proof(YiVu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
pose proof(YibA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower
D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch)as Step.
destruct(Ycp _ _ _ U P)as(Up&Sp).
assert(Earlier:YiUi start s(lower+1+1)bs tx msg fence first(payment_history L s)).
{ intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)). }
destruct(Seeds lower(N.le_refl _))as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
assert(Heads:forall x,live_history L s x ->Yam Yap x=true ->lower+1+1<=clock x ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(Yib8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s(lower+1)D Up Sp(fun h B=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre(conj Past(conj On(conj EarlierTime(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Ext:forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x).
{ intros x0 Hist0 On0 Time0.
refine(YYo input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At _ _ Entry(fun x Hist On Time=>proj1(proj2(Heads x Hist On Time)))
(YiUc input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp(N.le_trans _ _ _ Sponge Low)_ _(YiUf start s lower bs pl rows n bo arr tx log buf msg fence first L Map Fuel _ _))x0 Hist0 On0 Time0).
1,3:exact(proj1 Geo).
1,2:destruct Geo as(_&A&B&C&_);lia.
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
- refine(YiZz input ctxt s0 k s lower lower bs pl rows n bo arr tx log buf msg fence first floor owns _
D At(N.le_refl _)Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady _(Yib3 input ctxt s0 k lower lower s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
+intros z((R&Link) &_).
exact(conj(proj1 R)(conj(Yej z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
+intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Chained:forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->exists ev rec tail,YaM x ev rec tail).
{ intros x Hist On Time.
destruct(proj1(proj1(proj2(Yib8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch)x Hist On Time)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_);exists ev,rec,tail;exact(conj E(conj Cur Spill)). }
assert(Stored:forall a,YdE L s a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Past&On&Time&Same&Hist).
destruct(Chained x Hist On Time)as(ev&rec&tail&Chain).
exists((ev,rec)::tail);exact(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Same(Ext x Hist On Time ev rec tail Chain)). }
assert(Sites:YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower).
{ refine(Yij5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower M Own Room SubR Geo Stored Restore _ _).
- intros a Hit Names.
refine(YHI input ctxt s0 k lower Ybu a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Low Arr Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ At Hit)Room).
+split;reflexivity.
+destruct Under as(o&Reach&Dr);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Dr Hit)).
- refine(YiVq input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s s D U P Digit Nib Sponge Low Floor Arr Under At _ Room SubR Bound Geo Empty Target _);[constructor|].
refine(Yib7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance _(conj Fuel(conj Step(conj Inputs Dispatch0)))).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
exact(Yij3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Init Sites).
Qed.
End Driver.
End Qckh.
Module Qwb.
Import Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
 
Lemma Yitq input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->code start=Yh ->reached QG.entry_call start driver s ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->Y7 s bs tx msg fence first owns ->Yi5 s msg owns ->
(Yne(Yc0 s) ->YoC s bs msg(Yc0 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym2 owns s ->YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 s)) ->Yj5 s lower L ->
(forall cut,lower<=cut ->Yj5 s cut L ->
(forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE L s a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel s ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE L s a cut ->YfM sel a) ->forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->
(YigQ arr tx dir owns)x) ->
(YJ4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)start s lower ->
(YigS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower lower/\
(forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,YdE L s a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,YfM sel s ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE L s a lower ->YfM sel a).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel0 Limits Supply.
assert(Map:mapped start)by exact(conj Code(YR guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,Y7 x bs tx msg fence first owns ->YgDH x).
{ intros x(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
exists bs;split;[exact Bs|change(w2n Yz)with scratchStart in Hi;lia]. }
assert(After:w2n log+YJ<=w2n tx)by(destruct Geo as(_&JEnd&Gap&Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Facts:forall cut,lower<=cut ->Yj5 s cut L ->
(YigS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower(cut+1) ->(forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,YdE L s a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,YfM sel s ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE L s a cut ->YfM sel a)).
{ intros cut Le Fuel Dispatch.
assert(Uc:YD QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YC QG.entry_call start cut)by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->cut<=clock b ->YdE L s a(cut+1) ->L a ->
(List.In(w2n op)Yfr ->Y8c bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End(pre&Prefix&Guard&Tick&Same&Hist)Live Writer
wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia)
(ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist)))))Live Writer wide Choice More
steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(YibA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel DispatchAt)as Step.
destruct(Yib8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel Step DispatchAt)as(Regions&Heads).
destruct(Seeds cut Le)as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Uc1:YD QG.entry_call start(cut+1))by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:YC QG.entry_call start(cut+1))by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->Y7 y bs tx msg fence first owns/\
Yao y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yax y).
{ intros y((R&Link) &_);exact(conj(proj1 R)(conj(Yej y bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
destruct(YifB input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L
D At Uc1 Pc1 Front(proj1 Geo)After Bound Geo(fun z Pr G Time=>Fuel z Pr G ltac:(lia))Query0 Journal Tables
Heads Light LaunchReady Regions Layout Clean)as(Packets&Buff&Writers&Motion&Steps).
assert(Every:forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(YYo input ctxt s0 k s(cut+1)bs pl rows n bo arr tx log buf msg fence first L
D At(proj1 Geo)After(fun B=>Entry ltac:(lia))Packets Steps x Hist On T). }
assert(Storage:forall a,YdE L s a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&T&Same&Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Same(Every x Hist On T ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->Y5D s(clock last-1)).
{ refine(Yiej input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L
D Map At Uc Pc Front(proj1 Geo)After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full&Stack&Own0&Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
refine(conj Heads(conj Every(conj Storage _))).
exact(fun sel=>Yic1 s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves). }
assert(Build:forall cut,lower<=cut ->Yj5 s cut L ->
(YigS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower(cut+1) ->(YigT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)start s cut).
{ intros cut Le Fuel Dispatch.
destruct(Facts cut Le Fuel Dispatch)as(Heads&Every&Storage&Clear).
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage Clear x Hist On T). }
pose proof(YigU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Supply Build)as Derive.
split;[exact(Derive lower(N.le_refl _)Fuel0)|].
refine(Facts lower(N.le_refl _)Fuel0(Derive(lower+1)ltac:(lia)_)).
intros x Past On Time;exact(Fuel0 x Past On ltac:(lia)).
Qed.
End Driver.
End Qwb.
Module Qcki.
Import Qcgu QrC QcZw Qcal Q6Q Qqb Qkq Qvf Qr6 QaV QuS QrS Qb9 Qcam Qls Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QHB QBH QuM Q5E QeE Qqw Qnp.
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
Import SourceSemantics Parameters.
Import QaA Qb6 Q8N QbT Qar Qb5 QT QU Qdz Qca QkD Qan Qba QaF Qa1 QQ QaK Qcg Qai Qcr Qeg QJ Qfm QeT Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qb4 Qe9 Qct QaR QN QhQ QG Qa8 Qaz QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid.
Import QWA FrameIterationWork.
Import QcTb Qu6 QfO Qad Qcbe Qcbb Qcbc Qcbd QdW Qas Qlz QYw QmA QdB Qcbg Qcc4 Qm4 QYl QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq Qcv QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Qae Q80 QnM Qmm QcTZ Qls Qca7 QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI Qab Qaa Qaj QaM QrA QcYa QcQz Qav QcM QbK Qac Qzt QlX QpG Q7p Qbx QcQ7 QON Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qar Qb5 Qhr QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF Qah QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 Qj3 QkG QkN QcN Qct QaR QN QhQ QG Qaz Qcu.
Import QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW Qcb Qie QcVK QtC QZe QeN QjT Qiq QJ QoR Qdt Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QMv QbF QdY Qcv QcZJ QbV Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qr6 Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO Qwb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax x) /\Ycl x.
 
Theorem Yitr input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->code start=Yh ->reached QG.entry_call start driver head ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->Y7 head bs tx msg fence first owns ->Yi5 head msg owns ->
(Yne(Yc0 head) ->YoC head bs msg(Yc0 head)) ->
(forall child,YF head child ->Ybg head child msg) ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ym2 owns head ->
(high+1<=clock head ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 head)) ->Yj5 head high Live ->Ybc start pl ->Ygl start driver head ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->Live head ->Ye4 dir(w2n arr+128) (w2n tx)sel head ->YfM sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->YJ4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high ->
(YigT bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high) /\
(YigS bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high high) /\
(forall a b,reached driver head Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->high<clock b ->YdE Live head a high ->Live a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->
(Ybs ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax ep) ->YiVj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns ep high) /\
Yij4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high.
Proof.
intros D start U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Entry HeadFuel
Nib Origin SubR Init Selected ClearHead Incl Sizes SupplyAt.
assert(M:mapped start)by exact(conj HeadCode(YR _ _ _ D)).
pose proof(proj1 Geo)as Before.
assert(After:w2n log+YJ<=w2n tx)by(destruct Geo as(_&A&B&C&_);lia).
assert(Arr:w2n arr+128<=w2n tx)by(destruct Geo as(_&_&_&C&_);exact C).
assert(CatalogFloor:w2n arr+128<=floor)by(destruct Geo as(_&_&_&_&C);exact C).
assert(Balance:YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YO2 input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
YqJ).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXW input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YqJ u v/\Yax v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygl start Qcv.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
exact(proj2(YHI input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(Yn _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
 
assert(ReadParts:forall cut,high<=cut ->Yj5 head cut Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a(cut+1) ->YfM sel a) ->
(forall a,reached driver head Ybu a ->Ybt a log ->YE6 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybu) /\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YD QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YC QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycp _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbY start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
YqJ).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YqJ u v/\Yax v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybu a ->Ybt a log ->YE6 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybu).
{ intros a Here Names.
refine(YHI input ctxt s0 k cut Ybu a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YB b len p ->YXV Qcv.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M(Qav.Yae _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi0K bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Ye4 dir(w2n arr+128) (w2n tx)owns a).
{ exact(YOA a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(Yidm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(Yipp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(Yiea bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>YigZ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
exact(conj PublishSites(conj LocalFinish Reads)). }
assert(ReadAt:forall cut,high<=cut ->Yj5 head cut Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a cut ->YfM sel a) ->covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\
forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Ye4 dir(w2n arr+128) (w2n tx)sel x).
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache.
destruct(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Ylz _ _ _ _ O)))as(_&Finish&Reads).
split;[exact Finish|].
intros x Hist On T.
exact(YBg Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Hist On ltac:(lia)). }
pose proof(Yitq bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Balance Entry HeadFuel)as Build.
destruct Build as(Dispatch&Heads&Every&Stored&ClearCache);[|exact SupplyAt|].
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T.
destruct(ReadAt cut Le Fuel0 Heads0 Every Stored ClearCache)as(_&Reads).
pose proof(Reads x Hist On T)as Read.
split;[exact(YOA x dir(w2n arr+128) (w2n tx)sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YTH _ _ _ Hist)(conj On(conj T(conj eq_refl Hist)))))). }
destruct(ReadAt high(N.le_refl _)HeadFuel Heads Every Stored ClearCache)as(LocalFinish&Reads).
split.
{ intros x H O T;refine(conj(Heads x H O T)(conj(Every x H O T)_)).
pose proof(Reads x H O T)as Read.
split;[exact(YOA x dir(w2n arr+128) (w2n tx)sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YTH _ _ _ H)(conj O(conj T(conj eq_refl H)))))). }
split;[exact Dispatch|split].
- intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
refine(proj2(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(YnB _ _ _ _ pre a Same(Reads pre Hist On Tick)).
- intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(Yze pre a dir _ Frame(Y5f _ _ _ _ _(Reads pre Past On Time))).
Qed.
End Head.
End Qcki.
Module Qckj.
Import QsJ Qlz Qm4 QrC Qid QciC QbF QaA QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qt1 QcjB Qse QkO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qckh Qcki QuI Quv Qup Qus QwJ QdX.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax x) /\Ycl x.
Theorem Yits input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->code start=Yh ->reached QG.entry_call start driver head ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->Y7 head bs tx msg fence first owns ->Yi5 head msg owns ->
(Yne(Yc0 head) ->YoC head bs msg(Yc0 head)) ->
(forall child,YF head child ->Ybg head child msg) ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ym2 owns head ->
(Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 head)) ->Yj5 head high Live ->Ybc start pl ->Ygl start driver head ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->Live head ->Ye4 dir(w2n arr+128) (w2n tx)sel head ->YfM sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->high<clock x ->forall Inv,ordinary_storage_entry start head x bs pl rows n bo arr tx log buf dir msg fence first owns Inv.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes last Prefix On Tick Inv.
assert(Uy:YD QG.entry_call start(high))by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:YC QG.entry_call start(high))by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YO2 input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YR _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YJ4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(YGl bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0(YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D(conj Code(YR _ _ _ D))At eq_refl SubR H17 H8 H9(YGm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D(conj Code(YR _ _ _ D))At Uy Py(YGk bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Yitr bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)D Uy Py(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior&Dispatch&Inputs&Restore).
 
destruct(Ycp _ _ _ Uy Py)as(Uz&Pz).
assert(Keep:forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->high+1<=clock x ->live_history Live head x/\ (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\Yax x) /\Ycl x).
{ intros x0 Px Ox Tx.
refine((Yitp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(Ylz _ _ _ _ O)Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(Ylz _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr&St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(Ylz _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Keep last Prefix On ltac:(lia))as(H&L).
destruct(Prior last H On ltac:(lia))as((Bank&Pack&Target&Journal) &Store&_&Read).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr L))))(conj Store(conj H11 Read))).
Qed.
End Head.
End Qckj.
Module Qckk.
Import Qgf QcfS.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb3 QY QaF Qcg QdB QcPp Qj3 QkG QkN Qct QN Qaq Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qckf.
Lemma ordinary_target_seed {F}(s:state 64 F)bs msg(owns:word 64->N->Prop):
(forall ev,YF s ev ->Yj s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yj s msg 32=Word ptr) \/
(exists key,Yj s msg 32=Word key/\aligned 3 key=true/\w2n msg+176<=w2n key/\Yb6 20 owns key)) ->w2n msg+40<=scratchStart ->owns(n2w 88:word 64)(w2n bs+80-88) ->Yi5 s msg owns/\
(Yne(Yc0 s) ->YoC s bs msg(Yc0 s)) /\
Ym2 owns s.
Proof.
intros Ptr[(key&Low&High&Name)|(key&Name&A&Beyond&Query)]Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intro Root;exact(YiGx(Yc0 s)bs msg Root Ptr(ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:Yb6 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j&J& ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YB;rewrite(YnA key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(YlC _ e r _ Ch _(spill_root(Yc0 s)e r Tag))as Eq.
injection Eq as ->.
apply YiGu;split.
+left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import QciC QbF QaA QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qt1 QcjB Qse QkO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuI Quv Qup Qus QwJ QdX QciF QYw QmA QdW Qas QuN QfO QciD QcjR Qb5x Qb5t Qlz Qckj QrC QYl Qnp Qcgr.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition ordinary_reservation_inputs(start s:S) :=YyO s dir(w2n tx) /\Yby s msg/\
Yax(Yc0 s) /\YKb s dir/\
(forall ev,YF s ev ->Yj s ev 112=Word msg/\Ybg s ev msg/\Ybj s ev 16=0) /\
Yitl s bs tx msg fence first/\
Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 s) /\
ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1).
Theorem reserved_active_heads input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygl start driver s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->w2n(YE bs)+64<=w2n arr+128 ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->ordinary_reservation_inputs start s ->exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) /\
GW start wide s/\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit&Warm&Links&Cache&Fields&Dest&Entry&Roots&Due).
destruct(Yic2 s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(proj1 Live)Limit Warm(proj2(proj2(proj2(proj2 Bounds)))))as(hp&parts&records&zones&index&Hptr&Max&Frozen&Group&Span).
set(base:=fun b len=>owns b len \/ (Yen s hp dir parts records zones b len \/YZ index b len)).
destruct(Yitm s bs tx msg fence first base Group Dest)as(wide&Wide&Incl&TargetSeed).
assert(Cover:Ye4 dir(w2n arr+128) (w2n tx)wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len(or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h&_&_&_&_&_&Hi&BT&_&_&MF&FH&_&_&_&_&_&_&_&Bds).
change(w2n Yz)with scratchStart in Hi.
assert(Area:wide(n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide(fun e E=>proj1(Fields e E))TargetSeed ltac:(lia)Area)as(QueryW&Initial&Target).
assert(Stack:Ycl(Yc0 s)).
{ destruct(proj1(proj1 Entry))as(ev&rec&tail&root&stack& (Start&_&e&r&Act&C&Fr&Lo&Hi0&_) &_).
pose proof Start as(A' &C' &_).
unfold YF in Act,A';rewrite Act in A';injection A' as<-.
rewrite C in C';injection C' as<-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=Yic4 s(w2n tx)wide).
pose proof(Yic6 s dir(w2n arr+128) (w2n tx)wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len(proj1 Z))as(Lp&Sz&_).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj(fun b len Own=>Incl b len(or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL&LB&BA&AT&AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:YD QG.entry_call start cut)by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:YC QG.entry_call start cut)by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(Yits bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp(fun high Le0=>Seeds high ltac:(lia)) (proj1 M)At Digit Sponge Low ltac:(lia)ltac:(lia)
(fun b len R=>Base b len(or_introl R))Bound Bounds Journal Wide QueryW Initial(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E)))Map(Base _ _(or_intror(conj eq_refl eq_refl)))Room Target Entry(Fuel _)Nib Out Base(conj(conj(proj1 W)(Ycc(Yc0 s)s eq_refl Links))
(registered_stack_frame(Yc0 s)s eq_refl Stack))Selected(Yic5 s(w2n tx)wide) (fun b len R=>proj1 R)Sizes
x(YTH _ _ _ H)O ltac:(unfold cut;lia)_).
Qed.
Theorem ordinary_reserved_return input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygl start driver s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->w2n(YE bs)+64<=w2n arr+128 ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~YzW s ->~YAy s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~YzW s/\~YAy s))as[(A&B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(Protect _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _(Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&_&Base&W&Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qckk.
Module Qckl.
Import QQO QhQ Q7B QqS QT0 Qmi QaR QdB QcGF QcGN QcGH Qac Qdz QKZ QaD QcGB QcGE QcGA QcGO QZi Qb3o QTJ QbQT Qah.
Import panLang.
Import QcGP QcGr QOm QZ QY.
Import string.
Import mlstring.
Import QU Qtn QcGD.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import QDp Qb3P Qaj QiI QM4 QUu QcGs QCR.
 
Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len/\YB b len a) ->forall en mid val packet stop,let owns:=Yah base packet stop in
Y1b en bs tx msg fence first owns ->Yvd en tx fence ->Ybt en log ->YhpG en msg fence ->Yj en msg 24=Word(n2w 0) ->Yy7 en msg ->YL0 en bs tx msg fence first ->wrapper_packet_origin start lower(Yi guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yi guestFn_account_deployable)en ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YCe mid bs tx log msg fence first owns/\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns(KeyRegion&Target)InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(YhrG en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YhpF en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:Yvd mid tx fence/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(YerJ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+destruct(Covered a W)as(b&len&R&C);exists b,len;split;[left;now left|exact C].
+exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YB;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(YhpH en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YII en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yerw(Yi guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End Qckl.
Module Qckm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuN Qod Q7s QZ6 QaA Qar Qc0 QbF Qbo Qfm QaD.
Import Qxn QMI Qao Qah Qad.
Section Cache.
Variables(start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap(s:S):P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&_&h&_&_&_&H&A&L&_).
exists h;auto.
Qed.
Lemma exit_transfer(s t:S)hp:mapped s ->table_heap_frame s t hp hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W(w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(Ytw s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.
Lemma exit_move(s t:S):mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h&H&A&L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold Yo;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.
Lemma exit_ev(s:S)val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h&H&A&L).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold Yo;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End Qckm.
Module Qckn.
Import QY Qjn.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Open Scope N_scope.
Import HostMemory.
Import Qckm QuN QaF QbQW QbQV Qag Qij Qsq QOx QZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_create_finish).
Local Opaque evaluate Yh guestAst.
Section Deposit.
Variables(start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).
 
End Deposit.
End Qckn.
Module Qcko.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QavS QaF Qap QZ QHU QcN QaR Qbo Qae QJ Qaf Qab Qaa QQ QG QT QN QbI QwG QdT Qam QaU Qd2 Qa2 Qag ProtectedGlobal Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import HostMemory.
Import QbQR Qod QuN QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yitt {F}(s t:state 64 F)f args p ls rt r:mapped s ->Yg8J f ->QJ.entry_call s f args p ls rt ->let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(YbI _ _(Ybx _ 4)p _ en t _(proj1 M)Run).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "refill_frame_state_gas")=Some([],(Yi guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yh(strlit "frame_halt")=Some([(strlit "err",One)],(Yi guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(Yaj s(strlit "frame_halt")vs[(strlit "err",One)]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qcko.
Module Qckp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbQR QcH QJ Qaf QT QN QcR Qa2 Qg2 Q5z QaF Qak QaG QQ QG Qaa Qab Qbo Qae Qap Qad QavS Qbn QaU QZ QbG QtW Qdj ProtectedGlobal QU.
Open Scope N_scope.
Import QOv Qbu Q74 QdN Qah Qac Qao QDU QbQT Qcko QbQS.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YF s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:YhR start(strlit "evm_empty")).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->YN q f args ->forall s p ls rt r z,reached root start q s ->P s ->YF s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Lemma Yitu q f args:List.In f Yg8N ->YN q f args ->forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg8P s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg8J f).
{ unfold Yg8J;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg8K s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H(Yitt s z f args p ls rt r Ms Helper Enter Run) (same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma Yitv f args:f<>strlit "create_finish" ->List.In f Yg8N ->Yd0 root start live(YtH f args).
Proof.
intros NotFinish Member;refine(YZR root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YF;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(Yitu q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[YtH YeN local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma Yitw q:(q=Yg8Q \/q=Yg8R) ->Yd0 root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg8S s t q child h r Ms Ev Fr(YqU _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|exact Ps]|unfold YF;now rewrite G].
Qed.
Theorem Yitx:forall s r t,reached root start YDs s ->live s ->Ya s(strlit "msg")message ->evaluate(YDs,s)=(r,t) ->YaX r ->live t.
Proof.
assert(SameLive:forall s t,Yl t=Yl s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YF(Yl t)child);rewrite E;exact A. }
unfold YDs;apply(Yg8L root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(Yitu YDs(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbMc.
+apply Yitv;[discriminate|cbn;tauto].
+apply Yitv;[discriminate|cbn;tauto].
+apply Yitv;[discriminate|cbn;tauto].
+apply Yitw;now left.
+apply Yitw;now right.
Qed.
End Catch.
End Qckp.
Module Qckq.
Import QY Qjn.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(Yn9(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjr).
Proof. reflexivity. Qed.
Import HostMemory.
Import SourceSemantics.
Import Qckm QuN Qckp QcG8 Qai QaF QcR Qaj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate Yh Yjr YDs.
Section Return.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
 
Definition returned_creation_site(q:prog 64)(x:S):=exists s ls rt fr mid,caller_path(Yn9(strlit "process_message"))Ye5 s root entry/\
reached root entry Ye5 s/\
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt/\
let call:=set_locals ls(dec_clock s)in
Ya call(strlit "msg")msg/\
evaluate(Ycj,call)=(Some(panSem.Return(ValWord fr)),mid) /\
lower<=clock mid/\P mid/\
reached Yjr(set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))q x.
Definition creation_exit_steps:=
(forall s ls rt fr mid,caller_path(Yn9(strlit "process_message"))Ye5 s root entry ->reached root entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->P mid) /\
(forall q args s p ls rt r z,YN q(strlit "state_restore")args ->reached root entry q s ->returned_creation_site q s ->P s ->QJ.entry_call s(strlit "state_restore")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->lower<=clock z ->P z) /\
(forall q args s p ls rt r z child,Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YN q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->YF s child ->YH child ->QJ.entry_call s(strlit "create_finish")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->lower<=clock z ->P z).
End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit(start:S)lower entry last v bs arr tx msg fence first packet:mapped start ->base_addr start=n2w sourceBase ->YhR entry(strlit "evm_empty") ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start root entry ->evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->Ya entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg(Process&Restore&Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(YaO _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(YgK _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(YjU _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
destruct(YRv _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0n _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:YH fr).
{ refine(QAl.YcSV start _ mid _ fr lower Map _
_ _(or_introl eq_refl) (Yn _ _ _ _ _ _ Root Inside)Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia)Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia)Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached Yjr en q x ->returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,YN q(strlit "state_restore")args ->YcF Yjr en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(Yn _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V(TailSite q x Hit)Ps Ent E Flow(Timed _ _ _ _(YbN _ _ _ _ _ _ _ _ _ V Here Ent)E)). }
assert(Discard:Yd0 Yjr en P YhpT).
{ unfold YhpT.
refine(YZR Yjr en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[YtH YeN local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached Yjr en YDs x ->P x/\QaF.YF x fr ->Ya x(strlit "msg")msg ->evaluate(YDs,x)=(r,out) ->YaX r ->P out/\QaF.YF out fr).
{ apply Yitx;[exact Me|exact Fr|exact(YqU _ _ _ _ _ InTail Empty)|exact same|exact Move|exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(Yn _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> &Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr(Yhpd u p ls0 rt0 msg(YP _ _(proj1 M)_ _ V)Bound Enter0)Here V(TailSite q u Visit)Previous Active Fr Enter0 Exec Flow(Timed _ _ _ _(YbN _ _ _ _ _ _ _ _ _ V Here Enter0)Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YhpX Yjr en P fr msg Me same(exit_ev start bs arr tx msg fence first packet)Catch
Discard
en _ last_(reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Qckq.
Module Qckr.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import QaA Qgf Qb8R Qar QY QT QU QbF QQ QdR Qab QdB QJ QaV Qac Qb9 Qb8Y QCY Qb8g QcN QiL QcGJ Qb8S QiI Qaxb Qaar Qew QaR QaQ Qae QaW Qcu.
Open Scope N_scope.
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Abbreviation insert:=(Yi guestFn_htab_set).
Local Abbreviation del:=(Yi guestFn_htab_del).
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
End Replay.
End Qckr.
Module Qcks.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz Qac Qaa Qbu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Opaque evaluate Yh guestAst.
Definition creation_undo_rows(s:S)bs arr tx msg fence first:=Yax s/\exists log0,cache_journal_clear s bs arr tx log0/\
exists pl rows n bo buf address floor,YbO bs tx log0 bo arr floor/\
YjM s bs pl rows n bo arr tx first log0(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem creation_undo_cache(start s z:S)bs arr tx msg fence first packet args body ls rt r:mapped s ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in
evaluate(body,call)=(r,z) ->Yaf r ->process_cache_exit start s bs arr tx msg fence first packet ->
(forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->creation_undo_rows call bs arr tx msg fence first) ->process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcD s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdED call z rv Eq Ev)as ->.
exact(process_exit_frame start call(empty_locals call)bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links&log0&Clear&pl&rows&n&bo&buf&address&floor&Bounds&prior&Roll&Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior
Ms Links Bounds Roll Low Clear Ev Live).
Qed.
End Qcks.
Module Qckt.
Import QY Qjn.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Open Scope N_scope.
Import HostMemory.
Import Qckm QuN Qckn Qckq Qcks QaF QcR Qb8a QOx Qag Qij QMI QaR Qxn.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Local Example finish_body:YnD(strlit "create_finish")=Yi guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Writers.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
End Writers.
End Qckt.
Module Qcku.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz Qac Qaa Qbu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Opaque evaluate Yh guestAst.
Import QJq Qcks QcL1 QfM QcI QhD Q2F Qr8.
 
Lemma Yity(s:S)bs pl rows n bo arr tx log buf msg fence first floor:YbO bs tx log bo arr floor ->Yax s ->YpJ s bs pl rows n bo arr tx log buf msg fence first ->creation_undo_rows s bs arr tx msg fence first.
Proof.
intros Bounds Links(ws&kb&X&_&item&address&inner&Placed&_&_&_&Rows&Sep).
split;[exact Links|exists log;split].
- intros w q Live _ b len Seg _ _.
destruct(live_cache_unique s ws item w q(proj1(proj2 Placed))Live)as(-> & ->).
refine(Yi2p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r I c k R;exact(Sep r I b len c k(or_intror(or_intror Seg))R).
- exists pl,rows,n,bo,buf,address,floor;split;[exact Bounds|].
destruct Rows as(prior& (rn&State) &Floor).
exists prior;split;[exists rn,inner;exact State|exact Floor].
Qed.
End Qcku.
Module Qckv.
Import QY Qjn.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Open Scope N_scope.
Import HostMemory.
Import Qckm QuN Qckn Qckq Qcks QaF QcR Qb8a QOx Qag Qij QMI QaR Qxn.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Import SourceSemantics.
Import QbF Qckt QcjG QMv Qod QcN QaA Qar Qcu Qdz QdX QwJ Qic Qaz Qan Qai Qaj Qcku QJq Qgf.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=Yax s/\YpJ s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
End Inputs.
 
End Qckv.
Module Qckw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz Qac Qaa Qbu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Opaque evaluate Yh guestAst.
Import QJq Qcks QcL1 QfM QcI QhD Q2F Qr8.
Import QTV QCY Qckv QciM QAo QaF Qap Qbo Qae QkZ Qny.
Section Transfer.
Variables(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:YbO bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Lemma Yitz(s t:S):Yl t=Yl s ->Pre s ->Pre t.
Proof.
intros Eq(L&w&kb&X&B).
split;[exact(Ycc s t Eq L)|exists w,kb,X].
destruct Bounds as(BL&LB&BA&AT&_).
exact(Y8R s t bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)Eq B).
Qed.
Lemma Yiu0(s t:S)h top:table_heap_frame s t h top ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pre s ->Pre t.
Proof.
intros Step Names(Links&w&kb&X&B).
split;[exact(YtM s t bs tx msg fence first X h top(proj1 B)Step Links)|exists w,kb,X].
destruct Bounds as(BL&LB&BA&AT&_).
destruct Step as[H T A Cap Bs Ts Dom Byte Keep].
refine(YiUM s t h top bs pl rows n bo arr tx log buf msg fence first w kb X
H T A Cap Dom Byte _ BL ltac:(lia) (fun a _=>Keep a)B).
intros k[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try assumption;apply Names;cbn;tauto.
Qed.
Lemma Yiu1(s:S)v:Pre s ->Pre(set_global(strlit "ev")v s).
Proof.
intros Live;pose proof Live as(_&w&kb&X& (h&old&fresh&warm&Ptr&A&Cap&_) &_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Yiu0 s _ h h);[|intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate|exact Live].
constructor;[exact Ptr|unfold Yo;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Cap)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
Lemma Yiu2(s t:S)child err:mapped s ->YF s child ->YH child ->evaluate(Yi guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")err),t) ->Pre s ->Pre t.
Proof.
intros M A Fr Run Live.
pose proof Live as(_&w&kb&X& (h&old&fresh&warm&Ptr&Al&Cap&_) &_).
destruct(Yis8 s t child h err M A Fr Ptr Al Cap Run)as(Frame&_).
destruct(Yglr s child t err M A Run)as(G&_).
apply(Yiu0 s t h h Frame);[intros;now rewrite G|exact Live].
Qed.
End Transfer.
End Qckw.
Module Qckx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz Qac Qaa Qbu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Opaque evaluate Yh guestAst.
Import QJq Qcks QcL1 QfM QcI QhD Q2F Qr8.
Import QTV QCY Qckv QciM QAo QaF Qap Qbo Qae QkZ Qny.
Import Qax Qbj Qaf QN QT QbQT QcG5 QHI Qckw QcR.
Definition Yiu3(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")|_=>false end.
Definition restore_free f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"])).
Lemma Yiu4:forallb(YaG Yiu3 restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variable P:S->Prop.
Definition Yiu5(p:prog 64)(s:S):=forall q x,reached p s q x ->Yiu3 q=true ->P x.
Local Abbreviation G:=Yiu5.
Lemma Yiu6 p(s:S):mapped s ->excludes_site Yiu3 restore_free p=true ->G p s.
Proof.
intros M E q x At Mk.
pose proof(YaU _ _ Yiu4 p s q x(proj1 M)E At);congruence.
Qed.
Lemma Yiu7 s f args p ls rt:mapped s ->QJ.entry_call s f args p ls rt ->restore_free f=true ->G p(set_locals ls(dec_clock s)).
Proof.
intros M E Ok;apply Yiu6;[exact M|exact(Yer _ _ Yiu4 _ _ _ _ _ _(proj1 M)E Ok)].
Qed.
Lemma Yiu8 a b(s:S):G a s ->(forall t,evaluate(a,s)=(None,t) ->G b t) ->G(Seq a b)s.
Proof.
intros L R q x At Mk;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma Yiu9 k sh e p(s:S):
(forall v,eval s e=Some v ->G p(set_var k v s)) ->G(Dec k sh e p)s.
Proof.
intros IH q x At Mk;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma YiuA g a b(s:S):G a s ->G b s ->G(If g a b)s.
Proof.
intros L R q x At Mk;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma YiuB(s:S):mapped s ->P s ->G YhpT s.
Proof.
intros M Init q x At Mk;destruct(Ya2 _ _ _ _ At)as[(_& <-)|(u&z&Step&Tail)];[exact Init|].
unfold YhpT,YtH in Step;inversion Step;subst.
eapply Yiu7;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
Qed.
End Locate.
End Qckx.
Module Qcky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz Qac Qaa Qbu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Opaque evaluate Yh guestAst.
Import QJq Qcks QcL1 QfM QcI QhD Q2F Qr8.
Import QTV QCY Qckv QciM QAo QaF Qap Qbo Qae QkZ Qny.
Import Qax Qbj Qaf QN QT QbQT QcG5 QHI Qckw QcR.
Import Qckx Qckq QbG Qah QU.
Local Example YiuC:YnD(strlit "create_finish")=Yi guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variables(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:YbO bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation G:=(Yiu5 Pre).
Lemma handler_restores(s:S):mapped s ->Pre s ->G Yg8M s.
Proof.
intros M Live;rewrite deposit_handler_shape;apply Yiu8.
- exact(YiuB _ s M Live).
- intros t E;apply Yiu6;[exact(YQ _ _ _ _ E M)|reflexivity].
Qed.
Lemma deposit_restores(s:S)child:mapped s ->YF s child ->YH child ->Pre s ->G YDs s.
Proof.
intros M A Fr Live q x At Mk.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
unfold YDs in Step;inversion Step;subst.
- eapply Yiu7;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
- lazymatch goal with|Ent:QJ.entry_call s _ _ ?p ?ls ?rt,E:evaluate(?p,_)=(Some(Exception _ ?err),?t)|-_=>assert(Fn:p=Yi guestFn_create_finish)by(rewrite(YDT _ _ _ _ _ _(proj1 M)Ent);exact YiuC);subst p;pose proof(Yiu2 bs pl rows n bo arr tx log buf msg fence first floor Bounds(set_locals ls(dec_clock s))t child err M A Fr E(Yitz bs pl rows n bo arr tx log buf msg fence first floor Bounds s(set_locals ls(dec_clock s))eq_refl Live))as Rest;pose proof(YQ _ _ _ _ E M)as Mt;refine(handler_restores _ _ _ q x Tail Mk);[exact Mt|eapply(Yitz _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds t);[reflexivity|exact Rest]]end.
Qed.
Lemma tail_restores(s:S)child:mapped s ->Ya s(strlit "child")child ->YH child ->Pre s ->G Yjr s.
Proof.
intros M Name Fr Live;rewrite deposit_tail_shape;apply Yiu8.
- apply YiuA;[|apply Yiu6;[exact M|reflexivity]].
apply Yiu9;intros v _.
set(a:=set_var(strlit "parent")v s).
apply Yiu8;[apply Yiu6;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a YhpR=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(YQ _ _ _ _ E M)as Mt.
change(evaluate(set_ev YhpR,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
apply Yiu9;intros err _;apply Yiu8.
+apply(deposit_restores _ child);[exact Mt| |exact Fr|].
*unfold YF;cbn[set_var set_locals set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*eapply(Yitz _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds(set_global(strlit "ev")(ValWord child)a));[reflexivity|].
apply(Yiu1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds).
exact(Yitz _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds s a eq_refl Live).
+intros u Ex;apply Yiu6;[exact(YQ _ _ _ _ Ex Mt)|reflexivity].
- intros t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[w]| |]|]eqn:C in E;try discriminate E.
destruct(negb _)in E.
+exfalso;refine(Ydza _ _ _ _ E);reflexivity.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-.
apply Yiu8;[exact(YiuB _ s M Live)|].
intros u Ex;apply Yiu6;[exact(YQ _ _ _ _ Ex M)|reflexivity].
Qed.
End Locate.
End Qcky.
Module Qckz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz Qac Qaa Qbu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Opaque evaluate Yh guestAst.
Import QJq Qcks QcL1 QfM QcI QhD Q2F Qr8.
Import QTV QCY Qckv QciM QAo QaF Qap Qbo Qae QkZ Qny.
Import Qax Qbj Qaf QN QT QbQT QcG5 QHI Qckw QcR.
Import Qckx Qckq QbG Qah QU.
Local Example YiuC:YnD(strlit "create_finish")=Yi guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Definition finish_mark(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "create_finish")|_=>false end.
Lemma no_nested_finish:forallb(YaG finish_mark restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variable(s:S)(child:word 64).
Local Abbreviation args:=([Var Local(strlit "msg");Var Local(strlit "child")]:list(exp 64)).
Definition finish_location(p:prog 64)(u:S):=forall q x es,reached p u q x ->YN q(strlit "create_finish")es ->es=args/\Ya x(strlit "child")child/\
Yl x=Yl(set_global(strlit "ev")(ValWord child)s).
Local Abbreviation G:=finish_location.
Lemma excludes_finish p u:mapped u ->excludes_site finish_mark restore_free p=true ->G p u.
Proof.
intros M E q x es At Call.
pose proof(YaU _ _ no_nested_finish p u q x(proj1 M)E At)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as(-> &_);discriminate No.
Qed.
Lemma finish_seq a b u:G a u ->(forall t,evaluate(a,u)=(None,t) ->G b t) ->G(Seq a b)u.
Proof.
intros L R q x es At Call;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_decl k sh e p u:
(forall v,eval u e=Some v ->G p(set_var k v u)) ->G(Dec k sh e p)u.
Proof.
intros IH q x es At Call;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma finish_if g a b u:G a u ->G b u ->G(If g a b)u.
Proof.
intros L R q x es At Call;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_catch u:mapped u ->Ya u(strlit "child")child ->Yl u=Yl(set_global(strlit "ev")(ValWord child)s) ->G YDs u.
Proof.
intros M Name Eq q x es At Call;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(v&z&Step&Tail)].
- destruct Call as(_& <-);exact(conj eq_refl(conj Name Eq)).
-
assert(Mz:mapped z)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
refine(excludes_finish v z Mz _ q x es Tail Call).
unfold YDs in Step;inversion Step;subst.
+eapply Yer;[exact no_nested_finish|exact(proj1 M)|eassumption|reflexivity].
+reflexivity.
Qed.
Lemma finish_tail:mapped s ->Ya s(strlit "child")child ->G Yjr s.
Proof.
intros M Name;rewrite deposit_tail_shape;apply finish_seq.
- apply finish_if;[|apply excludes_finish;[exact M|reflexivity]].
apply finish_decl;intros v _.
set(a:=set_var(strlit "parent")v s).
apply finish_seq;[apply excludes_finish;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a YhpR=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(YQ _ _ _ _ E M)as Mt.
change(evaluate(set_ev YhpR,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
apply finish_decl;intros err _;apply finish_seq.
+apply finish_catch;[exact Mt| |reflexivity].
unfold Ya,a;cbn[set_var set_locals set_global globals set_globals locals];rewrite !FLOOKUP_UPDATE;exact Name.
+intros u Ex;apply excludes_finish;[exact(YQ _ _ _ _ Ex Mt)|reflexivity].
- intros t E;apply excludes_finish;[exact(YQ _ _ _ _ E M)|reflexivity].
Qed.
End Locate.
End Qckz.
Module Qcl0.
Import QCY Qcu.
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
Import Qb3 QbiW QbiV QbiX QbQW QY QT QU QZ Qap Qbg QaF QaU QQ Qvd Qab QdB QJ QaV Qah QCY QcN Qaa QaR Qaq QmR Qae Qbo Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QciM QMv QciN Qse QMI Qag Qij.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciO Qckm QuN Qckv QJq Qod QlS Qac Qar QhD Q2F Qckw.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
 
Definition install_key(s:S):=exists key wide,Yj s msg 32=Word key/\
Y7 s bs tx msg fence first wide/\Yb6 20 wide key.
Lemma install_cache(s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->Ync s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_&w&kb&X&_&item&addr&inner& (Place&Prefix) &Gap&Sep&_).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep(YEW s w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))).
Qed.
Theorem root_deposit(entry last:S)child r:mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YF entry child ->YH child ->Ya entry(strlit "child")child ->Ya entry(strlit "msg")msg ->install_key entry ->Yax entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->evaluate(Yi guestFn_create_finish,entry)=(r,last) ->Yaf r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms(key&wide&Cell&Tables&Query)Links Publish Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(YgrU entry last child msg ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YgrW c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YZr entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h&_&_&_&Ph&_&_&_&_&_&Gap&Fits&_).
unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
unfold Yj in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:YYl bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YFN entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaO _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgM entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(YtM entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yy last=Yy y)by(rewrite<-Back;exact(f_equal(@Yy _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbg.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(Yis8 entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(YgM entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qcl0.
Module Qcl1.
Import QCY Qcu.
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
Import Qb3 QbiW QbiV QbiX QbQW QY QT QU QZ Qap Qbg QaF QaU QQ Qvd Qab QdB QJ QaV Qah QCY QcN Qaa QaR Qaq QmR Qae Qbo Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QciM QMv QciN Qse QMI Qag Qij.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciO Qckm QuN Qckv QJq Qod QlS Qac Qar QhD Q2F Qckw.
Import QN Qckz Qcl0 Qckq Qckx Qcky Qdz Qcks Qcku Qgf QcH Qao QcR QcG5 QaU QcjG QcJf.
Import extra.
Lemma YiuD(s:S)p ls rt child:code s=Yh ->Ya s(strlit "child")child ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->Ya(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch in V;destruct(FLOOKUP(locals s)(strlit "msg"))as[m|]in V;[injection V as<-|discriminate V].
assert(Fn:FLOOKUP Yh(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yi guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate L].
Qed.
Section Transfer.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Definition YFb(s:S):=Pre s/\Reg s/\install_key bs msg tx fence first s.
Lemma YiuE(s t:S)child:mapped s ->YbO bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->Yl t=Yl(set_global(strlit "ev")(ValWord child)s) ->YFb s ->YFb t.
Proof.
intros M Geo Owned Room Eq(Pre0&R&key&wide&Cell&Tables&Query).
pose proof Tables as(h&_&_&_&H&A&Cap&_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite(f_equal(@globals 64 HostMemory.HostMemory)Eq:globals t=globals(set_global(strlit "ev")(ValWord child)s)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
pose proof(f_equal(@memory 64 HostMemory.HostMemory)Eq:memory t=memory s)as Mem.
assert(Frame:table_heap_frame s t h h).
{ constructor;[exact H|unfold Yo;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)Cap)|apply Names;discriminate|apply Names;discriminate|exact(f_equal(@memaddrs 64 _)Eq)|exact(f_equal(@be 64 _)Eq)|intros;now rewrite Mem]. }
split.
- exact(Yitz _ _ _ _ _ _ _ _ _ _ _ _ _ Geo _ t Eq(Yiu1 _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s(ValWord child)Pre0)).
- split.
+refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M R Owned Room Frame _ _);apply Names;discriminate.
+exists key,wide;split;[unfold Yj;now rewrite Mem|split;[|exact Query]].
destruct Frame as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YFN s t bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older).
Qed.
End Transfer.
End Qcl1.
Module Qcl2.
Import QY Qjn.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Open Scope N_scope.
Import HostMemory.
Import Qckm QuN Qckn Qckq Qcks QaF QcR Qb8a QOx Qag Qij QMI QaR Qxn.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QbF Qckt QcjG QMv Qod QcN QaA Qar Qcu Qdz QdX QwJ Qic Qaz Qan Qai Qaj Qcku QJq Qgf.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=Yax s/\YpJ s bs pl rows n bo arr tx log buf msg fence first.
Import Qckv Qckx Qcky Qckw Qai Qaj.
Import Qcl1 Qckz Qcl0 QciO Qse Qav.
Local Example root_finish_fn:YnD(strlit "create_finish")=Yi guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables(pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result(process_input:S->word 64->S->Prop):=
(forall s ls rt fr mid,caller_path(Yn9(strlit "process_message"))Ye5 s root entry ->reached root entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->process_input call fr mid/\Data mid).
Theorem root_exit_steps:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start root entry ->YbO bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall call,reached root entry(Yi guestFn_create_finish)call ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->root_child_result(fun _ _ mid=>P mid) ->creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->exists mid en fr,mapped mid/\Data mid/\YH fr/\Yl en=Yl mid/\
Ya en(strlit "child")fr/\reached Yjr en q x).
{ intros q x Origin.
destruct Origin as(s&ls&rt&fr&mid&Path&At&Enter&Name&Run&Cut&_&Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(YbN root entry Ye5 s _ _ Ycj ls rt At
ltac:(split;reflexivity)Enter)as Visit.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:YH fr).
{ refine(QAl.YcSV start _ mid _ fr lower M Base
_ _(or_introl eq_refl)Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia)Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia)Sy A). }
pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Named:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))Enter E Flow Cache _).
intros rv ->Exec Diff.
destruct(Origin q x Site)as(mid&en&fr&Mm& (Live&_) &Fr&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact Mm).
assert(Mk:Yiu3 q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as(-> &_);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr(Yitz _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live)q x Tail Mk)as Init.
destruct(Yitz _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x(set_locals ls(dec_clock x))eq_refl Init)as(L&Bag).
exact(Yity _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid&en&fr&Mm&Data0&Frame&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> &Ch&Ex).
assert(Act:YF x fr).
{ change(YF(Yl x)fr);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(QaF.YF x child)in Active;unfold QaF.YF in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=Yi guestFn_create_finish).
{ rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in*.
assert(Fc:Yl call=Yl(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(Yl x=Yl(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(Yl(set_global(strlit "ev")(ValWord fr)(Yl en))=Yl(set_global(strlit "ev")(ValWord fr)(Yl mid)));now rewrite Eq. }
destruct(YiuE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
mid call fr Mm Geo Owned Room Fc Data0)as(Pre&Reg&Key).
pose proof(YbN root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z fr r Mx Owned Room Act Frame(YiuD x _ ls rt fr(proj1 Mx)Ch Enter)Nm Key(proj1 Pre)
(Publish call Visit)E Flow Cut(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre)
(process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.
End Qcl2.
Module Qcl3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuN Qb3r QzF QbD Q75.
Local Example collision_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)Ys6=true.
Proof. vm_compute;reflexivity. Qed.
Theorem packet_cache_writes(start s t:S)bs arr tx msg fence first packet p rv:mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->
(p=YkN \/ (p=Ys6/\Ybh s)) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run(world&item&owns&bytes&Guard&MsgGap&Owned&End&Work&Place&Live&Gap&Apart&Tables).
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(YbI k _(Ybx k 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(YbI _ _(Ybx _ 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[apply YirP;auto|exact collision_ws]. }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[->Empty]].
{ intros a Bound;refine(YeFn s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YWh ->scalar_field[]e).
{ intros d e I;cbn[YWh List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRh YWh s t packet rv Out Empty Fields Run)as(_&Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YWh List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yq in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:Y7 t bs tx msg fence first owns).
{ refine(YeFc s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h&H&A&Cap&Low&Cache).
all:(pose proof Cache as(_& (_&Slot) &_&Room&Ready);destruct Place as(lo&hi&Min&Forest);pose proof Forest as(tab&_&_&_&_&Eq&Limit&_);unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(Yrr s t world bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(Yiz s t h h world item Cache(N.le_refl _)Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YB in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YV in Sep;lia.
Qed.
End Qcl3.
Module Qcl4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QZ QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qait Qay QbX Qad.
Import QN.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yi guestFn_increment_nonce).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y50:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YA8 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YCn a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Import Qa2 QbI QaO.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiuF {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u v,Yl v=Yl u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yo pre hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Y50 in Run.
destruct(YRv _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y50;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(QbI.Yd2 _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaD nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydd3 before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&Frame).
destruct(YaD nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaD nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Ypj in End;subst finish.
destruct(Yc5 updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yaj updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybi _ nonce_store eq_refl _ _ _ Store Logic.I),
(Ybi(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybi _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yo;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbI key _(Ybx key 5)nonce_copy(Check key In)before copied None(YP _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yl saved=Yl last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.
Import QDp QiL QcN QSy QHN QM5 QaR QaD QcG9 QcG8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YuP(tx log fence:word 64)(u:S):=Yei tx log u/\Ypb u tx fence.
Import QcSP Qgf.
Lemma YJG tx log fence(s t:S):Yl t=Yl s ->YuP tx log fence s ->YuP tx log fence t.
Proof. intros E((Links&J) &St);split.
- exact(conj(Ycc s t E Links)(YA9 s t tx log E J)).
- change(Ypb(Yl t)tx fence);now rewrite E. Qed.
Section Fee.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation pre s:=(Yvd s tx fence/\reg s/\YuP tx log fence s).
Theorem YiuG(entry last:S)ret:mapped entry ->evaluate(nonce_body,entry)=(Some(panSem.Return ret),last) ->pre entry ->owns packet bytes ->w2n msg+176<=w2n packet ->owns fence(w2n first-w2n fence) ->w2n log+YJ<=w2n tx ->
(forall en z v,reached nonce_body entry getter en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->pre en ->evaluate(getter,en)=(Some(panSem.Return v),z) ->pre z) ->
(forall en z v,reached nonce_body entry commit en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->pre en ->evaluate(commit,en)=(Some(panSem.Return v),z) ->YuP tx log fence z) ->YuP tx log fence last.
Proof.
intros M Run Init Owned Room Fence Below Read Commit.
refine(YiuF entry last ret(fun s=>pre s) (YuP tx log fence)M Init _(YJG tx log fence)Read _ _ Commit Run).
- intros s t E(C&R&W);split;[change(Yvd(Yl t)tx fence);now rewrite E|].
exact(conj(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)(YJG _ _ _ s t E W)).
- intros u _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros u v h top At(C&R&Fee&St)Frame Names.
split;[exact(Yeor u v bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YgM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
destruct Frame as[H E A Span B U D By W].
exact(fee_links_outside_message u v bs tx log msg fence first h top owns(proj1 R)Fence H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below(Names _(or_intror(or_intror(or_introl eq_refl))))Fee St).
Qed.
End Fee.
End Qcl4.
Module Qcl5.
Import QcI Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qar QY QU Qdz QbF Qjn QRx Qaj QQ QdJ QM4 Qmi QSS Qbr Qw1 QP9 QSx QQs Qab Qai QJ QQP QHh QYd QR0 QIz QgF Qic Qc0 Qa4 QN QG Qaz Qae QiB QFE Qtn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QXp QiI Qag Qa7 Qgo QeH QGe QaR.
Import alignment.
Import HostMemory.
Import QXF QeT Qzw QAV Qod QTf Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf Qaa Qac QU Qbr QeD Qw1 Qb38 QiI Qb3A QaA QaR Qc0 QbF QdJ QiV Qar Qr7 QtD QiG Qys QfJ Qcq Qbs Qf0 Qcm QaP Qbo Qae QJ Qaz QaD QY Qlo QiB Qsh QaK Qca QgF QZ Qbv QaV Qaj Qa4 QQ Qab Qam Qad Qdq Qb3B QiL Qaq QbP.
Open Scope N_scope.
Import Qce5 QuN Qchp QcTD QxN QMG QT Qic Qb3r Qb3s QEx QzF Q75 QbG QbD QmJ Qtl QaF2 QaX Qaus QC0.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.
Import Qchq Qcl3 Qchn Qckt Qckv Qod QJ Qac Qab QJq Qny Qgf Qcu QaD QCR Qcl4.
Definition creation_watch(msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=YB msg 176 a \/
(w2n log+YJ<=w2n a/\w2n a+8<=w2n packet/\
exists b len,owns b len/\YB b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->forall route last packet stop,let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdG route msg packet ->reached QG.entry_call start YdG route ->evaluate(YdG,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key YqC ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybf entry YdG route ->registered route ->Ync route bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start route bs arr tx msg fence first packet ->
(let cold:=fun s=>Ync s bs pl rows n bo arr tx log buf msg fence first in
let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in(forall ls rt mid val,let en:=set_locals ls(dec_clock route)in
QJ.entry_call route(strlit "account_deployable")YDS(Yi guestFn_account_deployable)ls rt ->reached create_branch route(Yi guestFn_account_deployable)en ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->clock last<=clock mid ->registered en ->cold en ->exit en ->
(YuP tx log fence mid/\YCe mid bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid/\Yax mid/\YpJ mid bs pl rows n bo arr tx log buf msg fence first/\cold mid/\exit mid/\(forall w q,YaC mid w q ->YaC route w q)) /\
(forall en mid val,reached create_branch route(Yi guestFn_process_create_message)en ->evaluate(Yi guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->clock last<=clock mid ->Ya en(strlit "msg")msg ->registered en ->cold en ->exit en ->(forall w q,YaC en w q ->YaC route w q) ->(YuP tx log fence en/\YCe en bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->Yax en ->YpJ en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->YdW start last bs arr.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init(Deploy&Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s/\Ync s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v)by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,Yl v=Yl u ->Q0 u ->Q0 v).
{ intros u v E(T&C);split.
- exact(Ygb u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,YaC s w q ->YaC route w q) /\Q0 s/\(YuP tx log fence s/\YCe s bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\Yax s/\YpJ s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,Yl v=Yl u ->Q u ->Q v).
{ intros u v E(Back&T& (Fees&J&Same) &Ln&w&kb&X&Pack).
split.
{ intros a q Z;exact(Back a q(Yqc v u a q Z(f_equal Yy(eq_sym E))
(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal(@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj(F0 u v E T)(conj(conj(YJG _ _ _ u v E Fees)(conj(YhrI u v bs tx log msg fence first owns E J)SameV))(conj(Ycc u v E Ln)_))).
exists w,kb,X;exact(Y8R u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdG route create_branch route).
{ rewrite(proj2 Yq1);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yerr route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
enough(Final:P last).
{ destruct Final as(world&item&kept&bytes&_&_&_&_&W&A&L&G&B&T).
exact(YirO start last bs arr tx msg fence first world item kept W A L G T(fun b len Seg Late=>proj2(B b len Seg Late))). }
refine(Yers route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(Yerq route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia)
(proj1(F0 route en eq_refl(conj Reg Cold))) (proj2(F0 route en eq_refl(conj Reg Cold)))Live)as(J&R&Ln&Bag&C&L&Back).
refine(conj L(conj(conj Back(conj(conj R C)(conj J(conj Ln Bag))))_)).
refine(Ytt _ en z _(strlit "evm_empty")_ Ex).
exact(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D(Yn _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+intros en z v To Ex T Name(Back& (R&C) &J&Ln&Bag)Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg)R C Live Back J Ln Bag).
+intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _(path_mapped _ _ _ _ Mr To)Output Room(or_intror(conj eq_refl E))Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _(path_mapped _ _ _ _ Mr To)Output Room(or_introl eq_refl)Ex Live).
Qed.
End Qcl5.
Module Qcl6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import Qix Qij Qar QT Qag QQO Qdz QOm Qav Qax Qan Qaj Qa7 QlU QdD QcU QQ Qcz Qbr Qai Qcw QfR Qaf QJ Qb8 QcV2 QcVE QRr QcPo QagX QhD Qic Qaa Qjg QN QG Qj1 Qcu Qii QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YiuH(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account") |_=>false end.
Example deploy_getter_obs_tables:forallb(YaG YiuH Yl4)(functions guestAst)=true/\
forallb(YaG YiuH Yjn)(functions guestAst)=true/\
YiuH QG.entry_call=false/\YiuH(Seq Yf3 YnL)=false/\
excludes_site YiuH Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YiuI input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yi guestFn_account_deployable)s msg packet ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yax s ->Ybt s log ->Y1b s bs tx msg fence first owns ->Yy7 s msg ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_)
((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(Y9b start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YP _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yeo st p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3n input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y5G input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiTp input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(Yvn s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y54 s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:YiuH(Yi guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(YkO YiuH start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)M(Qav.Yae _ _ _ D)U P Ob(Yn _ _ _ _ _ _ Wrapper Later)ltac:(lia))as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
exact(YiUP X ws kb Yeo st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Seed).
Qed.
End Qcl6.
Module Qcl7.
Import QcI QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import Qix Qij Qar QT Qag QQO Qdz QOm Qav Qax Qan Qaj Qa7 QlU QdD QcU QQ Qcz Qbr Qai Qcw QfR Qaf QJ Qb8 QcV2 QcVE QRr QcPo QagX QhD Qic Qaa Qjg QN QG Qj1 Qcu Qii QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QkL QcI QhH QfM Qar Qr8 Qn9 Qac Qfm Qpf Qid QcUy QeN Qae.
Open Scope N_scope.
Import Q7i Qod QuN Qchn QlS Qb6 QaR Qas Qaq Qaz QaD QiI.
Import Qcl6 Qla Qjp Q2F QaA QJq.
Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yi guestFn_account_deployable)s msg packet ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yax s ->Ybt s log ->Y1b s bs tx msg fence first owns ->Yy7 s msg ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall stop:word 64,Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start s bs arr tx msg fence first packet ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X/\
Ync t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet/\
(forall v q,YaC t v q ->YaC s v q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_)
((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(Y9b start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YP _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yeo st p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3n input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y5G input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiTp input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(Yvn s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y54 s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:YiuH(Yi guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(YkO YiuH start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)M(Qav.Yae _ _ _ D)U P Ob(Yn _ _ _ _ _ _ Wrapper Later)ltac:(lia))as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
intros stop Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp&Pin).
pose proof(proj2(Y6L bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(YiUI stamp X ws kb Yeo st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Pin)as Post.
split;[exact(proj1(Y6L bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YEW t ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Ymu ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj Work(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yij t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qcl7.
Module Qcl8.
Import QcI QfM QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar QT QU QOm QbF Qan QiG Qai QdB QJ QJq QXE Qic QaR QN QG QdX Qcu QYv QQ Qaj Qab Qb3R Qb3Q Qgc Qgn Qb3P Qaa Qao Qaf QZ QY Qb3n QcN Qaq Qae Qcl6 QQO Qdz QhD.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Import Qcl7 Qod QuN Qfo.
Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)en mid val packet stop:let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Y1b en bs tx msg fence first owns ->Ybt en log ->Yy7 en msg ->wrapper_packet_origin start lower(Yi guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yi guestFn_account_deployable)en ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered en ->Yax en ->YpJ en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->registered mid/\Yax mid/\YpJ mid bs pl rows n bo arr tx log buf msg fence first/\
Ync mid bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start mid bs arr tx msg fence first packet/\
(forall v q,YaC mid v q ->YaC en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key&extra&Addr&Gr&Operand) &_).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Protect:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yq;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yax mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(YiVD _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_(YiVF _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Y7a _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YB;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Out as(Ln& (Wide&Reg) &_).
pose proof(Yej mid bs tx msg fence first owns wide Wide(fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world&kb&X&Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old stop Tables(or_intror(conj eq_refl eq_refl))Fit Prior)as(Bundle&Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.
End Qcl8.
Module Qcl9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QT QU QDp QQ QbEC Qab QJ Qac QCY QcN QiL Qcu.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YiuJ:=
(forall en z v,reached body entry(Yi guestFn_get_account)en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yvd en tx fence ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return v),z) ->Yax en ->Yvd z tx fence/\ reg z/\ Yax z) /\
(forall en z v,reached body entry(Yi guestFn_modify_state_commit)en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yvd en tx fence ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return v),z) ->Yax en ->reg z/\Yax z).
Theorem YiuK:mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->Yvd entry tx fence ->owns packet bytes ->w2n msg+176<=w2n packet ->Yax entry ->YiuJ ->reg last/\Yax last.
Proof.
intros M Run Init Cold Owned Room Links(Read&Commit).
set(P:=fun s:state 64 F=>reg s/\Yax s).
assert(SameP:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s t E W). }
refine(YfXJ entry last ret(fun s=>Yvd s tx fence/\P s)P M(conj Cold(conj Init Links))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(Yvd(Yl t)tx fence);now rewrite E|exact(SameP s t E R)].
- exact SameP.
- intros en z v At Arg(C&R&W)Ev;exact(Read en z v At Arg R C Ev W).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(Yeor pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YgM pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
exact(YtM pre updated bs tx msg fence first owns h top(proj1 R)Frame W).
- intros en z v At Arg(C&R&W)Ev;exact(Commit en z v At Arg R C Ev W).
Qed.
End Nonce.
End Qcl9.
Module QclA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qgf QbI QT QU QDp QQ QcGB QcH QbQT Qj0 QdB QJ Qcl9 QcN QiL QiI QN Qcu.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s o:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition YiuL:=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in
reached QcH.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yb6 20 wide key ->reg en wide ->Yvd en tx fence ->YiuJ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide.
Theorem YiuM(s t:state 64 F):let call:=YtH(strlit "increment_nonce")[Var Local(strlit "target")]in
mapped s ->reached QcH.creation_body entry call s ->lower<=clock t ->Yhpl s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->Yax s ->YiuL ->evaluate(call,s)=(None,t) ->reg t owns/\Yax t.
Proof.
intros call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Links Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y58 s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcH.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(YiuK en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide
M Execute Ren Cold(or_introl Owned)Room(Ycc s en eq_refl Links)
(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold))as(Final&L).
pose proof(Ygb fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(conj(YdY _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact(Ycc fin(set_locals(locals s)fin)eq_refl L)].
Qed.
End Nonce.
End QclA.
Module QclB.
Import QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar QT Qdz QcGE QbF Qan Qaj QQ Qab Qai QJ QaV QXE QYv QclA Qcem QZi Qic Qb3o Qaa QG QdX.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate guestAst.
Theorem payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len) ->YbO bs tx log bo arr floor ->Ybt en log ->wrapper_packet_origin start lower(Yi guestFn_process_create_message)en msg packet ->reached QG.entry_call start(Yi guestFn_process_create_message)en ->w2n msg+176<=w2n packet ->YiuL en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold.
assert(Sub:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len B;left;exact(Protect b len B)).
split.
2:{ intros u z value Visit Arg R C Ev Links.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as Path.
destruct(YlU(Yi guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YOo u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
exact(proj2(Yimm u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Path))(Arg key Key)Query Sub Room
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev Links)). }
intros getter z value GAt Arg R ColdG Ev Links.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaO _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
assert(FromPacket:wrapper_packet_origin start lower(Yi guestFn_get_account)getter msg packet).
{ destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Path))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)getter z value key D U P Nib Sponge Bl Arr Floor FromPacket To Ev ltac:(lia)Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E) (Arg key Key)Query R ColdG)as(After&Final&_).
split;[exact After|split;[exact Final|]].
exact(proj2(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide getter z value
D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D FromPacket)To Ev ltac:(lia)Room Sub(ex_intro _ key(conj(Arg key Key)Query))
(YiVF _(or_intror(or_introl eq_refl))getter lower bs tx msg fence first wide key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto) (Arg key Key)Query)R Links)).
Qed.
End QclB.
Module QclC.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla QaA QiI Qcez QcGP QOm Qaq Qar QclA QclB QdX Qan Qdz QcN QaR QiG QbF Qae QiL Qac Qgf.
Theorem creation_prefix_registered input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbO bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YCe entry bs tx log msg fence first owns ->Yax entry ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->Yl call=Yl s ->let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
reg entry ->reg call/\Yax call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Protect Bounds Origin Root Room Msg((Storage&Key) &Names&_)Links Path Cut Frame reg Init.
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct(Yhpb entry s msg tx fence M Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ Ye5 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3D.YSE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YgM entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(YhqH entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
pose proof(YinB entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute(YHr entry z Data Dom Byte Links))as Lt.
destruct(YiuM entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns marked s(path_mapped _ _ _ _ M AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room Lt(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first entry packet stop owns
D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room)Inc)as(Rs&Ls).
exact(conj(Ygb s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)
(Ycc s call Frame Ls)).
Qed.
End QclC.
Module QclD.
Import QcI QfM.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla.
Theorem pinned_creation_prefix stamp input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YCe entry bs tx log msg fence first owns ->Yax entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->Ydu stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->Ydu stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site&l&v&Seen&Bound&_&_&_&_&Later)Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(Y9b start _(proj1 Map)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(Yhpb entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ Ye5 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3D.YSE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(YhpM entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yj entry msg 32=Word key)by(unfold Yj in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y54 z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Ydu stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(Yyv stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybv z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YHr entry z Data Dom Byte Links)as W.
pose proof(Yvn z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y58 z marked _ _ Execute)as(pc&ls&sh&rv&fin& (args&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yi guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(YnG z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiUL stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YSP en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yca en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y58 m s _ _ Inc)as(b&ll&rt&value&last&Enter&Call&_& ->).
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yd2 _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yi guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(YnG fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(YlU creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(pinned_frame stamp last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(YiTq stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init(Yn _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qac QfM Q7i Qod QuN Qchn QlS Qb6 QaR Qas Qaq Qaz QaD QiI.
Import Qcl6 Qla Qjp Q2F QaA QJq.
 
Theorem creation_prefix_caches input ctxt initial k lower(entry s call:S)msg packet bs pl rows n bo arr tx log buf fence first owns(stop:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YCe entry bs tx log msg fence first owns ->Yax entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->Yl call=Yl s ->YpJ entry bs pl rows n bo arr tx log buf msg fence first ->Y7 call bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start entry bs arr tx msg fence first packet ->YpJ call bs pl rows n bo arr tx log buf msg fence first/\
Ync call bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start call bs arr tx msg fence first packet/\
(forall v q,YaC call v q ->YaC entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E(ws&kb&X&Old)Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp&Pin).
pose proof(proj2(Y6L bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X
D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(Y6L bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YEW call ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Ymu ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yij call bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QclD.
Module QclE.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla Qcez QclA QclB QiG Qae QiL Qgf QaA Qar QY QT QU QT0 Qdz QOm QcGP QcGE QcGO Qav QbF Qan QZ Qaj QaD QQ QcGB QDD Qab Qai QbQT QcGr QdB QJ QaV Qac Qah QZi QcGN QCR QcGH QcN QKZ QcGC Qic QiI Qb3o QcGF Qaa QaR Qaq QhQ QG Qaz QdX QaN Qdm QcH QCK QcGe QcGs Qbo Qvd QQO.
Theorem creation_transfer_origin input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbO bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YCe entry bs tx log msg fence first owns ->Yax entry ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->Yl call=Yl s ->let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
reg entry ->forall(after:S)hp child,table_heap_frame call after hp hp ->Yj after child 112=Word msg ->exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
Y7 after bs tx msg fence first wide/\
Yj after msg 8=Word fence/\Yj after fence 152=Word(n2w 0) /\
Yj after msg 24=Word(n2w 0) /\Yy7 after msg/\
transfer_fields after msg tx fence child wide/\
(forall a,YB msg 176 a ->memory after a=memory entry a) /\
(forall b len a,owns b len ->YB b len a ->w2n log+YJ<=w2n a ->w2n a+8<=w2n packet ->memory after a=memory entry a).
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Links Path Cut Frame reg Init after hp child HF Link.
destruct Key as(target&previous&TargetCell&Gr&Operand).
destruct(YhrG entry bs tx msg fence first owns previous target Gr Operand Sender)as(YKj&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YKj b len).
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len)by(intros b len H;left;apply Included;exact H).
set(fields:=fun a=>YQJ msg fence a \/YB msg 176 a).
set(seen:=fun a=>fields a \/ (w2n log+YJ<=w2n a/\w2n a+8<=w2n packet/\
exists b len,owns b len/\YB b len a)).
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(FieldSpan:forall a,fields a ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[Field|Field];[exact(YhpF entry msg fence a(proj1 Env)Field)|unfold YB in Field;lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbO in Bounds;lia).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbO in Bounds;lia).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a[Fields|[Lo _]];[pose proof(FieldSpan a Fields)|];unfold YbO in Bounds;lia. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YB b len a).
{ intros a[Fields|(_&_&b&len&R&C)];[|exists b,len;exact(conj(or_introl R)C)].
exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YB;lia]. }
assert(BroadKey:YhpI entry bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(YdY entry bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Nonce:Yhpn entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as InnerPath.
destruct(YlU(Yi guestFn_process_create_message)entry _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)InnerPath Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YOo u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(YfsQ u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root InnerPath))(Arg key Key)Query _ Room _ AwaySeen
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as InnerPath.
pose proof(YaO _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root InnerPath)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier InnerPath))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yhpb entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ Ye5 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3D.YSE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:protected packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YgM entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj TargetTables(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(YhqH entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Mz Rz BroadKey Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct(Yhpo entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen
marked s(fun st=>commit_rows st tx fence)ltac:(intros u v E Q;change(commit_rows(Yl v)tx fence);now rewrite E)
(path_mapped _ _ _ _ Me AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room BeforeSeen Nonce Inc)as(Rows&Rs&K).
pose proof(Ygb s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)as Rc.
assert(RowsC:commit_rows call tx fence)by(change(commit_rows(Yl call)tx fence);now rewrite Frame).
pose proof(YOz call after bs tx msg fence first protected hp hp(proj1 Rc)ltac:(apply Protect;left;left;left;right;right;right;right;right;auto)HF RowsC)as RowsA.
destruct HF as[H T A Span BG TG Domain Byte0 Older].
pose proof(proj1 Rc)as(h&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Carry:forall a,seen a ->memory after a=memory entry a).
{ intros a W;rewrite Older by(pose proof(Fits _ _ Packet);pose proof(BeforeSeen a W);lia).
rewrite(f_equal(@memory _ _)Frame:memory call=memory s), (K _ W).
destruct(Saved a W)as(b&len&R&Fit);rewrite(Keep b len a R Fit).
now rewrite(f_equal fst Data:memory z=memory entry). }
exists protected;split;[intros b len I;left;exact I|].
split;[exact(YFN call after bs tx msg fence first hp hp protected(proj1 Rc)H T A Span BG TG Domain Byte0 Older)|].
pose proof(proj1 Env)as(_&_&E8&E152).
assert(WordAt:forall i,i+8<=176 ->Yj after msg i=Yj entry msg i).
{ intros i Fit;unfold Yj;apply Carry;left;right;unfold YB.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(Addr:Yj after msg 32=Word target)by(rewrite WordAt by lia;exact TargetCell).
split;[unfold Yj;rewrite(Carry(msg+n2w 8)%w ltac:(unfold seen,fields,YQJ;tauto));exact E8|].
split;[unfold Yj;rewrite(Carry(fence+n2w 152)%w ltac:(unfold seen,fields,YQJ;tauto));exact E152|].
split;[rewrite WordAt by lia;exact Zero|].
split;[exact(YII entry after msg(WordAt 32 ltac:(lia))Loc)|].
split;[|split].
2: { intros a W;apply Carry;left;right;exact W. }
2: { intros b len a R C Lo Hi;apply Carry;right;split;[exact Lo|split;[exact Hi|now exists b,len]]. }
refine(conj RowsA(conj Link(conj _(ex_intro _ target(conj Addr TargetQuery))))).
exists sender;split;[rewrite WordAt by lia;exact SenderCell|exact SenderQuery].
Qed.
End QclE.
Module QclF.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QiG QQ Qaq Qas Qae Qa3.
Open Scope N_scope.
Import QfO QtD Qbo.
Import QaD.
Definition Y68(tx log:word 64)(owns:word 64->N->Prop)(a:word 64):=w2n log+YJ<=w2n a/\w2n a+8<=w2n tx/\
exists b len,owns b len/\YB b len a.
End QclF.
Module QclG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QavS QadN QadO QadM QadP QBZ Qdj QaF Qai Qap Qa2 ProtectedGlobal Qag Qfw QU QaB QG QQ Qab QN QT Qaf QJ Qah Qac Qaa.
Import QavU QM2.
Lemma YiuN {F}(s t:state 64 F)child msg bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n(msg+n2w 48)%w<scratchStart ->evaluate(YxH,s)=(Some(panSem.Return rv),t) ->Yj t msg 48=Word bank.
Proof.
intros M Fr Ev Msg Bank Err Low Run.
set(a:=(msg+n2w 48)%w)in*;change(memory t a=Word bank).
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfs(strlit "ev")200)(Const(n2w 0)))(Seq YdE7(Seq YdE8 YdEB))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybl _ _ _ _ First)as(Lu&Gu),(Ybl _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbK _ _ _ _ _ _(Ybe s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&Wu&_).
destruct(YbK _ _ _ _ _ _(YdC u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YQ _ _ _ _ First M)as Mu;pose proof(YQ _ _ _ _ Second Mu)as My.
destruct(YeGs y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeGt z last child err a(YQ _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YbkF YdEB last a(proj1(YQ _ _ _ _ Halt(YQ _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdEB eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy;[exact Wu|apply(heap_away_child child a Fr Low);lia].
Qed.
 
Theorem YiuO {F}(start h t:state 64 F)lower child msg rv keys:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)keys=true ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->YfpC h h msg ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
(forall a,w2n a<scratchStart ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run(bank&Bank&Cell).
destruct(YeGx start h t lower child msg rv keys Check M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
split;[exact Keys|].
intros a Low;destruct(classic(a=(msg+n2w 48)%w))as[->|Away];[|exact(Words a Low Away)].
change(Yj t msg 48=Yj h msg 48);rewrite Cell.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdE5 h t _ Run)as(err&Err).
destruct(YdE4 h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaD journal_call YxH h t _ eq_refl End)as(u&Call&Rest).
destruct(YdEE h u(proj1 Mh)Snap Call)as(Frame&Names).
refine(YiuN u t child msg bank err rv(YQ _ _ _ _ Call Mh)Fr _ _ _ _ Low Rest).
- change(YF(Yl u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
Qed.
End QclG.
Module QclH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QavS QadN QadO QadM QadP QBZ Qdj QaF Qai Qap Qa2 ProtectedGlobal Qag Qfw QU QaB QG QQ Qab QN QT Qaf QJ Qah Qac Qaa.
Import QavU QM2 QclG Qbo Qad Qae QbP QkZ.
Import alignment.
Import ListNotations.
Definition YiuP:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap";strlit "ws"].
Lemma YiuQ:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)YiuP=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiuR {F}(start h t:state 64 F)lower child msg rv hp:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->YfpC h h msg ->Yo h hp ->aligned 3 hp ->w2n hp<=w2n Yz ->table_heap_frame h t hp hp/\
(forall k,List.In k YiuP ->FLOOKUP(globals t)k=FLOOKUP(globals h)k).
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Saved Ptr Al Max.
destruct(YiuO start h t lower child msg rv YiuP YiuQ
M B U P At Time Fr Ev Msg Snap Run Saved)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact Keys].
constructor;[exact Ptr|unfold Yo;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;right;left;reflexivity|apply Keys;right;right;left;reflexivity|exact Dom|exact Byte|].
intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QclH.
Module QclI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY Qky QU QcR Qaj QaN QQ QcH QaK Qdm Qe2 Qab Qai Qav6 QJ QCY QcN QiL QbJl Qic Qcb Qe9 Qaa QG QdL Qbo Qcu QcVf Qbq4 QagX Qij Qag Qbr QxN QkZ Qaf.
Open Scope N_scope.
Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s/\Yax s).
Definition YiuS(start:state 64 F):=forall s ls rt child z,caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->reached creation_body entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->forall after last hp,table_heap_frame call after hp hp ->
(forall key,List.In key YqC ->FLOOKUP(globals after)key=FLOOKUP(globals call)key) ->reached creation_body entry Yay after ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->opened_child_layout after child ->Yl6 after child ->Yj after child 112=panSem.Word msg ->Ydf after child msg ->linked after ->reg last ->YiVK after msg fence owns ->linked last.
Definition YiuT:=
(forall s ls rt child z,caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->reached creation_body entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->reg z ->YiVK call msg fence owns ->linked z).
End Creation.
Theorem YiuU input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YiuS entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->YiuT entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns.
Proof.
intros D start U P Origin0 Root0 PacketOwned MsgEnd Tail s ls rt frame mid Path At Enter en Name Run Cut((Group&Catalog) &Links)FinalMid Fields.
pose proof(YbN creation_body entry Ye5 s(strlit "process_message") [Var Local(strlit "msg")]Ycj ls rt At
ltac:(split;reflexivity)Enter)as VisitCall.
pose proof(Yn _ _ _ _ _ _ Root0 VisitCall)as Root.
assert(Origin:wrapper_packet_origin start lower Ycj en msg packet).
{ destruct Origin0 as(o&l&r&A&B&C&T&L&H&V).
exists o,l,r;exact(conj A(conj B(conj C(conj T(conj L(conj H(Yn _ _ _ _ _ _ V VisitCall))))))). }
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycp _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yh5Y input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yay after msg packet).
{ destruct Origin as(originSite&originLs&ret&R&E&V&T&Local&Heap&To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(After:Ybs after bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgM en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(Storage:forall key,List.In key YqC ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try(apply Keys;cbn;tauto).
destruct Origin as(o&l&v&Seen&Bound&_&_&_&_&Next).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals l(dec_clock o))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(Y9b start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(Yn _ _ _ _ _ _ From Next)as Here.
exact(eq_trans(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ after C(proj2 ws_pointer_after_init)
(Yn _ _ _ _ _ _ Here Visit)))
(eq_sym(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ en C(proj2 ws_pointer_after_init)Here)))). }
destruct(Tail s ls rt frame mid Path At Enter Name Run Cut(conj(conj Group Catalog)Links)after last hp Frame Storage(Yn _ _ _ _ _ _ VisitCall Visit)OriginAfter(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfp6 en bs tx msg fence first owns Group))
(conj After(YtM en after bs tx msg fence first owns hp hp Group Frame Links))
(Ygb mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)FinalMid)
(YiVN en after msg fence owns hp Fields ltac:(lia)Frame))as(Final&L).
exact(conj(Ygb last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Final)(Ycc last mid Exit L)).
Qed.
End QclI.
Module QclJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qgf Qar QY QT Qc7 Qdz QbFB QbAt QcGT QcR QbF QjA Qan QZ Qap QcGg QcGi QjW Qak Qbg QaF Qaj QaD QbG QaU QQ Qfb Qno Qab Qai Qbl QdB Qbs QdT QdG Q4w Qaf Qao QJ QcGd Qac QCY Qchy Qchz QZi QcN QiL QbAS Qic QcGe QcGf QYG Qaa QN Qaq QG Qae Qbo QjG Qam QbAR QdX Qcu.
Open Scope N_scope.
Local Abbreviation move:=(Yi guestFn_move_ether).
Import Parameters.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yi guestFn_frame_start).
Local Opaque Yh evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeH(strlit "move_ether")=true/\YeH(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import HostMemory.
Import QaR.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiuV(Inv:T->Prop) (s:T)lower bs tx msg fence first owns:=
(forall p,reached startup s prologue p ->Yl p=Yl s ->lower<=clock(snd(evaluate(prologue,p))) ->forall site args x body ls rt r z,YN site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Y7 z bs tx msg fence first owns ->Inv z) /\
(forall x ls z h top value,let en:=set_locals ls(dec_clock x)in
mapped en ->evaluate(emitter,en)=(Some(panSem.Return value),z) ->table_heap_frame en z h top ->Inv x ->Inv z).
Theorem YiuW input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(exists dst,Yj s msg 32=Word dst/\Yb6 20 owns dst) ->YF s child ->YH child ->Yj s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->YbO bs tx log bo arr floor ->
(forall en,reached startup s move en ->Ybt en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\YgX s child(rec+n2w 103)%w) ->commit_rows s tx fence ->
(exists from,Yj s msg 16=Word from/\Yb6 20 owns from) ->forall Inv,YiuV Inv s lower bs tx msg fence first owns ->Yire bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns Inv s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&FromS&QF)Inv(MoveInv&EmitInv)p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg Links Final IXold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YF p child)by(change(YF(Yl p)child);now rewrite Frame).
assert(LinkP:Yj p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycg p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq YuR Ykq)(YC2 p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YW1 p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p YuR(YC2 p msg))by(eapply reached_child;[exact Both|constructor]).
assert(From:Yj p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->Yd8(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(Yhqt start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:Ybpe(globals s)).
{ change(Ybpe(globals(Yl s)));rewrite Same;destruct Path as[R|Ch].
- exact(Ye0O start caller(proj1 M)R).
- exact(ProofBatch0118.QcGi.Yhqz start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yq in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YN site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\(Yax x ->Yax z)).
{ clear IXold Final Links;clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(YbN _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YP _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yl p)tx fence);now rewrite Frame).
assert(Dst:Yj p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Target)).
destruct(Yhqp p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcD x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof(proj1 RegP)as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(YdcZ p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgM p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp RegP(Sub _ _(or_intror(conj eq_refl eq_refl)))Room F _ _);now rewrite G. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto).
pose proof(YOz p en bs tx msg fence first owns h h(proj1 RegP)Protect F Rows)as RowsEn.
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
destruct(Yhqr input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Room Range
Sub Covered Sender Recipient QF QD Away J Geo ltac:(unfold high;intros;lia)
(fun u v val key Read Ou Addr Operand Ru Body Time a Later=>YhqQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp(Yn _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room Sub Addr Operand Ru)RowsEn Full Run Cut)as(Rz& (_&Hi) &Wa).
split;[exact Rz|split;[exact Hi|]].
intro Prev;exact(Yirc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z value from dst D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Room Sub Sender Recipient QF QD J Geo RowsEn Full Run Cut(Ycc x en eq_refl Prev)). }
pose proof(Yn _ _ _ _ _ _ Pre Visit)as Caller;pose proof(YbN _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YP _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(Ygb x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold Yfbd in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;split.
+exact(proj2(proj2(Move site args x body ls rt r z Here Caller Enter Run Flow Cut))Links).
+exact(MoveInv p To Frame CutP site args x body ls rt r z Here Caller Enter Run Flow(proj1 Final)).
- apply bool_decide_spec in Emit;subst f.
destruct(YcD x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:YgX p child floorA)by(change(YgX(Yl p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YN q(strlit "emit_transfer_log")actual ->YgX u child floorA).
{ intros q u actual Path H;apply(YtJ p u child floorA Fr Fresh);intros w Later.
refine(YW7 input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(Yn _ _ _ _ _ _ Rp At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
assert(Sys:YhR en(strlit "vm_system_address")).
{ apply(YqU _ _ _ _ _ Hit);change(YhR s0(strlit "vm_system_address")).
exact(Y1A _ guestAst _ s0 false ltac:(discriminate)D ProofBatch0082.QbAt.system_word). }
pose proof(YfFj input ctxt s0 k p en child floorA D(proj1 M)Rp At Ap Fr(AtEmitter site x args Caller Here)Low)as Layout.
pose proof(proj1 Re)as(h&os&fs&warm&Ptr&Al&Max&_).
pose proof(YfCL en z h value Me Sys Ptr Max Layout Run)as Words.
destruct(YfCJ en z emitter h value(or_introl eq_refl)Me Ptr Al Max Run Words)as(top&HF&Names&Ix).
split;[|exact(EmitInv x ls z h top value Me Run HF IXold)].
exact(YtM en z bs tx msg fence first owns h top(proj1 Re)HF(Ycc x en eq_refl Links)).
Qed.
End QclJ.
Module QclK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar QY QT Qdz QcGk QbF QjA Qan QZ Qaj QaD QQ Qab Qai QJ QcVf QZi QbFE QcN QIG Qic QN Qaq QG QdX QclJ Qchz Qcu Qk1 Qd2 Qap.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiuX(msg te a:word 64):=YiVJ msg te a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Definition YiuY(child a:word 64):=Yfbj child a \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w.
Lemma YiuZ {F}(s:state 64 F)msg te owns a:YiVK s msg te owns ->YiuX msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros Seed[W|R];[exact(YiVM s msg te owns a Seed W)|].
destruct(proj1(proj1 Seed))as(Cap&Gap&_).
change(w2n msg+176<=2952790016)in Cap.
destruct R as[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yiua child rec a:YH child ->w2n rec+104<=w2n child ->YiuY child a ->YeF child rec a/\w2n child<=w2n a.
Proof.
intros Fr Gap[W|R];[exact(Yfbk child rec a Fr Gap W)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(O:forall j,j=168 \/j=176 ->YeF child rec(child+n2w j)%w/\w2n child<=w2n(child+n2w j)%w).
{ intros j J;split;[split|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;repeat destruct In as[<-|In];try contradiction;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct R as[->| ->];apply O;auto.
Qed.
Theorem Yiub input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=Yi guestFn_frame_start in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiVK s msg fence owns ->Yfp2 s child ->Yj s child 112=Word msg ->YbO bs tx log bo arr floor ->
(forall en,reached startup s(Yi guestFn_move_ether)en ->Ybt en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\YgX s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yax s ->forall Inv,Yird Inv ->Inv s ->YiuV Inv s lower bs tx msg fence first owns ->reg t/\Yax t/\Inv t/\
(forall a,YiuX msg fence a \/YiuY child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields(Active&Fr&Empty&rec&Cur&Low&Gap)Link Geo Journal Logs Ready Run Cut R Links Inv Frames Initial Effects.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&Bt&Tf&Fm&Mf&_).
set(watch:=YiuX msg fence).
assert(Watch104:watch(msg+n2w 104)%w)by(left;left;right;right;reflexivity).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet)by(intros a A0;pose proof(YiuZ s msg fence owns a Fields A0);lia).
assert(Cover:forall a,watch a ->exists b len,owns b len/\YB b len a).
{ intros a A0;pose proof(YiuZ s msg fence owns a Fields A0);exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|unfold YB;lia]. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a A0;pose proof(YiuZ s msg fence owns a Fields A0);destruct Geo as(_&Hgeo&B&A&_);lia. }
destruct Fields as((_&Code) &_&Target&_&sender&Sender&Query&_).
pose proof(Yhr2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child
D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready(ex_intro _ sender(ex_intro _ owns(conj Sender(conj Query(proj1 R))))))as Actions.
pose proof(YiuW input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child
D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready(ex_intro _ sender(conj Sender Query)))as Transfers.
set(both:=fun a=>watch a \/YiuY child a).
assert(WithStack:Yfbm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns both s lower).
{ intros en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx)as((Rt&Keep) &Live).
split;[|exact Live];split;[exact Rt|].
intros a[W|Field];apply Keep;[left;exact W|right;exact(proj2(Yiua child rec a Fr Gap Field))]. }
refine(Yirf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns Inv s t child rec ret lower both(or_introl Watch104)_(path_mapped _ _ _ _ M Root) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room
Active Fr Empty Cur Low Gap Code Link WithStack Frames Initial(Transfers Inv Effects)Run Cut R Links).
intros a[W|H];[left;exact(proj2(Range a W))|right;exact(proj1(Yiua child rec a Fr Gap H))].
Qed.
Theorem Yiuc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=Yi guestFn_frame_start in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiVK s msg fence owns ->Yfp2 s child ->Yj s child 112=Word msg ->YbO bs tx log bo arr floor ->
(forall en,reached startup s(Yi guestFn_move_ether)en ->Ybt en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\YgX s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yax s ->reg t/\Yax t/\
(forall a,YiuX msg fence a \/YiuY child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields
Geometry Link Geo Journal Logs Ready Run Cut R Links.
destruct(Yiub input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links(fun _=>True)ltac:(split;intros;exact Logic.I)Logic.I ltac:(split;intros;exact Logic.I))as(Post&End&_&Keep).
exact(conj Post(conj End Keep)).
Qed.
End QclK.
Module QclL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QjA QT5 QgE Qb4 Qap Qd5 QY Qaw QN QT.
Import QZ QjW QbQW QIG.
Open Scope N_scope.
Definition Yiud(fr rec a:word 64):=w2n rec+104<=w2n a/\Yg8b fr a.
Lemma Yiue {F}(s t:state 64 F)fr rec msg:YH fr ->w2n rec+104<=w2n fr ->YgX s fr(rec+n2w 103)%w ->Yj s fr 112=Word msg ->
(forall a,Yiud fr rec a ->memory t a=memory s a) ->YgX t fr(rec+n2w 103)%w/\Yj t fr 112=Word msg.
Proof.
intros Record Gap Logs Link Keep.
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_&Top&_);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
split.
- apply(Ye0G s t fr _ Record Logs).
intros a A Loc;apply Keep;split.
+rewrite Yq in A by lia;lia.
+intros i I E;subst a;destruct Loc as[L|E].
*destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in L by lia;lia.
*apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- unfold Yj;rewrite Keep;[exact Link|].
split;[rewrite Yq by lia;lia|exact(YYc fr Record)].
Qed.
Lemma Yiuf {F}(s t:state 64 F)fr rec:YH fr ->w2n rec+104<=w2n fr ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yfp3 s t ->forall a,Yiud fr rec a ->memory t a=memory s a.
Proof.
intros Record Gap Cur(_&Keep)a(High&_).
apply(Keep rec Cur);intro E;subst a;rewrite Yq in High by(pose proof(w2n_lt fr);lia);lia.
Qed.
End QclL.
Module QclM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb5 Qap QclK QclL Qby QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yiug {F}(after head:state 64 F)child rec msg te:YH child ->w2n rec+104<=w2n child ->Ybg after child msg ->
(forall a,YiuX msg te a ->memory head a=memory after a) ->
(forall a,YiuY child a ->Yiud child rec a ->memory head a=memory after a) ->Ybg head child msg.
Proof.
intros Fr Gap(A&B)Low High.
assert(Field:forall i,i=168 \/i=176 ->memory head(child+n2w i)%w=memory after(child+n2w i)%w).
{ intros i I.
assert(Slot:YiuY child(child+n2w i)%w)by(right;destruct I as[->| ->];auto).
apply High;[exact Slot|].
destruct(Yiua child rec _ Fr Gap Slot)as((Outside&_) &Bound).
split;[lia|intros j J;apply Outside;cbn[List.In]in J|-*;tauto]. }
unfold Ybg,Yaa in*.
rewrite(Field 168(or_introl eq_refl)),(Field 176(or_intror eq_refl)),
(Low _(or_intror(or_introl eq_refl))),(Low _(or_intror(or_intror eq_refl)));auto.
Qed.
End QclM.
Module QclN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb5 QY QU Qcx QZ Qaj QQ Q52 Qmi Qai Qaf QJ Qby QCb QbC Qfe Qe9 QN QG Qam.
Open Scope N_scope.
Import asm.
Import panLang.
Import SourceSemantics Parameters.
Import extra.
Local Opaque guestAst Yh evaluate.
Theorem Yiuh input ctxt s0 k lower after child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yay after ->lower<=clock after ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->w2n msg+176<=scratchStart ->
(forall i,i=152 \/i=160 ->exists tab,Yj after msg i=panSem.Word tab/\w2n tab+88<=scratchStart) ->Ybg after child msg.
Proof.
intros D start U P At Time Child Msg Sized Tabs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yko _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x&Open&Call).
pose proof(YP _ _(proj1 M)_ _ Open)as Cx.
change(child_run root_open x YP9 after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Ybpv L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>set(entry:=en)in*;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Ybpv Lookup)as ->.
unfold Ya in Child,Msg;cbn[set_var set_locals locals]in Child,Msg.
rewrite FLOOKUP_UPDATE in Child,Msg;injection Child as ->.
change(Ya x(strlit "msg")msg)in Msg.
lazymatch type of Body with evaluate(_,_)=(Some(panSem.Return _),?z)=>rename z into mid end.
change(lower<=clock mid)in Time.
change(Ybg mid child msg).
destruct(YWT input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg Msg Sized)as(_&Heap).
assert(Bound:forall i,i=152 \/i=160 ->w2n(Yaa(memory x)msg i)+32<=scratchStart).
{ clear -Sized Tabs Heap;intros i I;destruct(Tabs i I)as(q&Slot&Fit).
change(Yj mid msg i=panSem.Word q)in Slot.
unfold Yj in Slot;rewrite Heap in Slot.
- unfold Yaa;rewrite Slot;change(w2n q+32<=scratchStart);lia.
- rewrite Yq by(assert(scratchStart<dimword 64)by reflexivity;lia);lia. }
destruct(YdEt input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg _
Sized Msg(Ybp x msg 152)Bound)as((tab&_&A&B) &K&_).
rewrite !Ybp in A,B;split;[injection A as A;injection B as B;exact(eq_trans A(eq_sym B))|exact K].
Qed.
End QclN.
Module QclO.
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
Import Qeb QaA QaB Qb91 QbMg Qbbb Qbbc Qcy Qar QY QT QU QnK Qan Qaj QOL QQ QbS Qs4 Qn5 Qab Qai QJ Qac QnS Qaa QaI QaR QNe QN Qaq Qas QG QK9 QaQ QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>Ye6 x tx 8 20).
Local Abbreviation BK:=(fun x:S=>Ye6 x bs 72 20).
Variables(root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y,RM x ->Yl y=Yl x ->P x ->P y.
Hypothesis Tx:forall x y key,RM x ->RM y ->mapped x ->TK x key ->Ya x(strlit "addr")key ->evaluate(YdZ 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v,RM x ->RM y ->mapped x ->BK x key ->Ya x(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y/\P y.
Theorem Yiui(s t:S)key ret:reached root start(Yi guestFn_get_pre_state_account_optional)s ->RM s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t/\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj2 installed_account_marks)in Run.
set(tail:=YmT(Yi guestFn_get_pre_state_account_optional)).
destruct(YaD(YdZ 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgaM bs pl rows n bo arr tx log builder msg fence first P Tx s u key Tables Ms Phase B Addr Mark I)as(Ru&Ku&Bu&Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj2 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
exact(YgaN bs pl rows n bo arr tx log builder msg fence first root start Map P Frame Block Witness u t key ret AtTail Ru Bu(YDM s u key Addr Mark)Tail Iu).
Qed.
End Account.
Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YB b len a ->memory y a=memory x a) ->P x ->P y.
Theorem Yiuj root(start s t:S)key ret:mapped start ->reached root start(Yi guestFn_get_pre_state_account_optional)s ->RM s ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Yiui bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(YuU x y bs tx msg fence first O E O0)|].
exact(Carry x y(fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Ylk x y 8 "addr" tx(Yx row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(YgaO bs tx msg fence first O BsR TxR MsgR P Carry x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yj(Yl en)tx 8=Word(Yx row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(YoV x y bs(Yx row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(YgaO bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem Yiuk {F} base root(start s t s0:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start(Yi guestFn_get_pre_state_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(Yiuj bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR(frozen owns base s0) (frozen_owned owns base s0)root start s t key ret Map Visit Tables Phase Block Addr Run _(conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit(conj Rx Own)Read).
Qed.
Theorem Yiul input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_pre_state_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yfxa bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yfxa bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Yfxb HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Yiui bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_pre_state_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(Yfxc bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(Yfxc bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Be&_).
refine(Yfxd bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+intro a;exact(Yfa8 x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark tx 72 a(or_introl(or_intror(conj eq_refl eq_refl)))).
+intros hp;exact(Yf5C x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)hp(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark(or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(Yfxg bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(Yfxe bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End QclO.
Module QclP.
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
Import QaA QbMW Qij QlS QcI Qjp QhH Qb8m Qxl Qb8q Qcy QY QT Qag Qa2 QU Qb8r QBg QsD Qsq Qan Qr8 Qaj QaD QOL QdD QkZ QQ QbS Qcz Qs4 QWq Qab Qai QmQ Qg2 Qaf QJ Qb8 QclO QaS Qcn QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yium {F}(s t:state 64 F)low ret:code s=Yh ->YaJ low(globals s) ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;refine(Yhw _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.
Theorem Yiun input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_pre_state_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yum s bs pl rows n bo arr tx log builder msg fence first L ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
Yum t bs pl rows n bo arr tx log builder msg fence first L/\
frozen(YGq(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGF(Yi guestFn_get_pre_state_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(Yiuk bs(Yi guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(Yium s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
Lemma Yiuo {F}(s t:state 64 F)r:panSem.code s=Yh ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbI _ _(@YmU F key) (Yi guestFn_get_pre_state_account_optional)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem Yiup input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_pre_state_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yo s hp ->Yf4O s t tx hp ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct(Yiun input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(Yium s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&Ptr&Grow&_).
pose proof(Yc3 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf4P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(Yiuo s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists log,YJ;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
Theorem Yiuq input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_pre_state_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(Yiul input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_&_&_&_&Keep).
destruct RM as(hp&_&_&_&H&_).
exact(Yiup input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
Theorem Yiur input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_pre_state_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->Ycf t ws bs/\YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QY.Yj in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
assert(W:YGF(Yi guestFn_get_pre_state_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Origin after_block_read en(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf5z en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfx2 ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O ws s t).
{ exact(Yiuk ws(Yi guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhe s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Yium s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_get_pre_state_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
End QclP.
Module QclQ.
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
Import QbI QaB Q1O Qxl Q2F QbjO QDN QT QU Qbig Qav Qan Qr8 QaD QdD QQ QbS Qcz Qc5 Qab Qai QbJ QJ Qb8 Qac QclP Qfc QgG QnS Qaa QN Qqq QG.
Open Scope N_scope.
Import ListNotations.
Local Example pre_decl_k:FLOOKUP Yh(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_pre_state_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma get_pre_state_account_shape:Yi guestFn_get_pre_state_account=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[loc "addr"]
(Seq(If Yqz Ygj panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Local Opaque evaluate guestAst Yh.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Theorem Yius input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_pre_state_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->Yba start ws ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Pl&Rows);exact(conj(Yrn a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(YcN a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yi guestFn_get_pre_state_account)s(Yi guestFn_get_pre_state_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yi guestFn_get_pre_state_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YnK s en tx 8 20 key E Phase)as Tx.
pose proof(YnK s en bs 72 20 key E Block)as Bs.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place&Cache) &Rows).
split.
- exact(Yiur input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key Tx Bs(Ad _ Addr)Cache Place).
- exact(Yiuq input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yi guestFn_get_pre_state_account)s)as Visit.
rewrite get_pre_state_account_shape in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ pre_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_pre_state_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place&Cache) &Rows).
pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&warm&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrl start b u hp Map(Yae _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(Yhe b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(Ygsl b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span(Ygaw b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(YwG b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc(fun k I=>Ygaw b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
End QclQ.
Module QclR.
Import Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qij Qhe Qar QT Qag QU Qan Qaj Qa7 QaD QlU QdD QQ Qcz Qbr Qai Qaf QJ Qb8 QRr QclQ QagX QhD Qic Qaa Qjg QaR QN QG Qaz Qcu Qii.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q7i Qod QuN Qchn QlS Qb6 QaR Qas Qaq Qaz QaD QiI.
Import Qcl6 Qla Qjp Q2F QaA QJq.
Import QfM QcI.
Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet(stop:word 64)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yi guestFn_get_pre_state_account)s msg packet ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yax s ->Ycb s bs tx msg fence first key ->Ya s(strlit "addr")key ->Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->YpJ s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Ync t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet/\
YpJ t bs pl rows n bo arr tx log buf msg fence first/\
(forall w q,YaC t w q ->YaC s w q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span(ws&kb&X&_&item&address&L&Place&Loc&JGap' &Empty&Rows&Sep)
(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(live_cache_unique s ws item world old(proj1(proj2 Place))Prior)as(Ew&Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(Y9b start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YP _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yeo st p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3n input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y5G input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof(Yvn s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links KeyGap)as Ix.
destruct(Ylf s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx&Bl).
destruct(Yius input ctxt s0 k lower Yeo st s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT&RowsT).
assert(Bag:YpJ t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(Yej t bs tx msg fence first _ owns Tables(fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _(conj RowsT _))))).
+intros b len Bad;contradiction.
+intros q I b len c width[Bad|Zone]Seg;[contradiction|exact(Sep q I b len c width(or_intror Zone)Seg)]. }
destruct PlaceT as(Placed&Prefix).
pose proof(YEW t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q(proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/Ymu ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yij t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QclR.
Module QclS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxN QY QT Qa2 QU QcGo QcGn Qap QaF QaD QaH QQ Qab Qjz Qga Qg2 QJ Qac QhD QqA QN Qae QTV.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_create_finish).
Import extra.
Local Opaque evaluate Yh.
Import HostMemory.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example after_read_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Y0U)YqC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yiut raised(s t:T)child ret bs pl rows n bo arr tx log buf msg fence first ws kb X:YH child ->mapped s ->YF s child ->evaluate(Y0U,s)=(Ydy raised ret,t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Fr M Ev Run Before After Old.
pose proof Old as((hp&os&fs&warm&H&A&Max&_) &_).
set(Q:=fun x:T=>Yo x hp/\memaddrs x=memaddrs s/\be x=be s/\
forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(YhrA Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P&Dom&Byte&K).
unfold Q,Yo;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte K))).
- intros x(P&_);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ _(P' &Dom&Byte&K).
unfold Yo in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(fun a _=>eq_refl)))). }
destruct End as(P&D&B&L).
refine(YiUM s t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H P A(conj(N.le_refl _)Max)D B _ Before After(fun a _=>L a)Old).
intros k I;exact(YbI k _(Ybx k 5)Y0U(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run).
Qed.
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YFr(strlit "ev")))(Yi guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
 
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yl v=Yl u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->evaluate(Y0U,u)=(Ydy raised rv,v) ->P v.
Theorem Yiuu raised(s t:T)msg key ret:mapped s ->YF s child ->Yan s child 112 msg ->Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->evaluate(YaI,s)=(Ydy raised ret,t) ->P s ->
(forall en fin v,reached YaI s(Yi guestFn_get_pre_state_account)en ->Ya en(strlit "addr")key ->evaluate(Yi guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(Yhr7 raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yj arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yj x msg 32)Fa)Key)).
destruct(Yhr8 raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YQ _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YQ _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbI _ _(@YmU HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
End QclS.
Module Qu0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad Qb3O Qb3Q Qcy QsO Qai Qgc Qgn QOL Qcz Qan QdD QTm QuU QQK QdX Qawi Qfb QqJ Qkx QCe Qbn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qcy Qgo QbT Qar QT Qc7 QU QcGR QcGE Qb3n QcGT Qax QbF Qan Qap QcGS QaT QaF Qaj Qbi QQ Qcz Qk1 Qbr QTm QuU Qab Qai QdB QOq Qce Qaf QJ QZ9 Q1W QcN Qic Qaa QN QG QbK8 QdX Qad.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import Parameters.
Import Qic QwJ QG Qaf QJ QQ Qaa Qac QU Qbr QeD Qam Qab Qad Qaj Qa4.
 
Definition wrapper_packet_origin {F}(start:state 64 F)(lower:N)p(en:state 64 F)msg packet:=exists site ls(ret:state 64 F),let entry:=set_locals ls(dec_clock site)in
reached QG.entry_call start YcP site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
(ret=ret/\ lower<=clock site/\
Ya entry(strlit "msg")msg/\Yo entry packet/\reached Ybf entry p en).
Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ybc start pl ->exists nib,FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Path To))as Later.
destruct(YEv input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Yk5 input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(Yo7 input ctxt s0 k out p en D R(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Path To))).
Qed.
Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->Ygl start root after.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(Yn _ _ _ _ _ _ Sub Path)).
Qed.
End Qu0.
Module QclT.
 
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF Qu0.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1 Qu0.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QDp Qb3p QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE Q9l QOv QdN Qbu Qb3o QZi QTJ Qas Qa3.
Local Opaque evaluate Yh guestAst.
Import QcGe QcGE QZi QbKy QcGF.
Local Abbreviation getter:=(Yi guestFn_get_account).
Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en key world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->w2n world<=w2n arr+128 ->w2n world<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall a,watch a ->w2n world<=w2n a) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y7a getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b&len&O& [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem transfer_read_frame(body:prog 64)world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YU4 body ->YeN Ylr(phrase_tree_check YTa Y7e 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Empty:Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)body Checked(fun s=>commit_rows s tx fence/\W s)mid val _ _ _ Me Run Cut Empty Init(conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame(Q&Words).
split.
2:{ intros a Seen;rewrite<-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct(Before a Seen)as(b&len&O& [_ BoundA]).
destruct(proj1 Reg)as(h0&os&fs&wm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
pose proof(Fit b len O);lia. }
exact(YOz s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R((S&h&Ptr&A) &Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R)a Seen)(Words a Seen)). }
destruct(YerN body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YOo z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg(Q&Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YPt z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YOo z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YUd x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YjW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v Code);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QclT.
Module QclU.
 
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import QclT QcGE Qic Q1W Qaj Qb8 QdX Qai QG Qu0.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p s ->lower<=clock t ->
((p=commit/\Ybt s log) \/ (p=getter/\wrapper_packet_origin start lower getter s msg packet)) ->mapped s ->Ya s(strlit "addr")key ->Yb6 20 owns key ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Live s ->commit_rows t tx fence/\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit&Query)Owned Room(BL&LB&BA&AT&AF)Rows Run((Tables&Catalog) & (w&item&Gaps&Place&Live0&Journal&Group) &
(u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ymu w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yij s bs tx msg fence first owns _ Tables(Yij s bs tx msg fence first X other Group Extra)). }
assert(Q:Yb6 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b&len&O&C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YB b len a/\
~(w2n log<=w2n a<w2n log+YJ)).
assert(Sub:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len/\YB b len a).
{ intros a(_&b&len&O&C&_);exists b,len;auto. }
assert(Post:commit_rows t tx fence/\
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\
forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> &J&Cap)|(-> &Origin)].
- exact(YfsP s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret
M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))ltac:(intros a(_&_&_&_&_&Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front&_&_&nib&Nib&Early).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w
D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next& (New&Cat) &Keep).
split;[exact Next|].
pose proof New as(top&_&_&_&After&Al&Limit&_).
destruct(Yhw p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)
(ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' &Ptr&Grow&_).
unfold Yo in After;rewrite After in Ptr;injection Ptr as<-.
assert(Stable:Ycf t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrr s t w bs lo hi(Yx item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Yki|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:YaC t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yiz s t h top w item Ready Grow(Yar _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YtY s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YB in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(YdY t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(YdY t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(YdY t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End QclU.
Module QMY.
 
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo Qvd Q75 QaR QiG Qys QbP QQ QN QT Qgx QFP QQM Qeg Qap QZ QbD Qaq.
Open Scope N_scope.
Import QcN Qah QbM0 Qac QaV Qbu Qao QcR QJ Qaf Qaa Qfb QdT Qam Qab Qae Qad QU.
Import panProps.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Example Yhqm:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeH(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh.
Import Qci0 QMI Qse QUv Qod QuN Qci QdG.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclU QbLq Q1Y QcGe Qdz QbKy Qic Qai QdB QlS QqS Qar QG Qu0.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Strong s:=(commit_rows s tx fence/\Live s).
Definition move_seed(s:S):=commit_rows s tx fence/\
exists sender recipient,Ya s(strlit "sender")sender/\Ya s(strlit "recipient")recipient/\
Yb6 20 owns sender/\Yb6 20 owns recipient.
Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
(forall s,reached move en commit s ->Ybt s log) ->YbO bs tx log bo arr floor ->mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows&sender&recipient&Sender&Recipient&QS&QR).
set(R:=fun x:S=>exists y,mapped y/\Strong y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial&Ru&Cold&Cache)Frame W Names Ix.
split.
{ destruct Cold as(world&item&_&_&_&_&Tables).
exact(YOz u v bs tx msg fence first _ h top Tables(or_introl(Yki _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(YgM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaO _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YRG en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YNd en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
assert(Route:(b=commit/\Ybt u log) \/ (b=getter/\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower b u v key value D Start U P(Yn _ _ _ _ _ _ Root At)ltac:(lia)Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YQ _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(Yirh en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj2 Yhqm)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 Yhqm)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbN _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
Definition move_seeds(p:S)lower:=forall site x args ls rt v y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args move ls rt ->reached prologue p move(set_locals ls(dec_clock x)) ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).
Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->Ybt s log) ->YbO bs tx log bo arr floor ->mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->move_seeds p lower ->YTk Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(Yn _ _ _ _ _ _ Root Visit)O(fun s Path=>Journal s(Yn _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End QMY.
Module QclV.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qais QfI Qbe QaB QY QT QU Qvc QQ QaWS Qab Qac Qah Qaf QJ Qbm QN QdC Qa2b Qae Qbo Qam Qait Qay Qad.
Module Receiver.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y9B(strlit "r"))
(Seq add_amount(Seq(Ydcz(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yi guestFn_u256_add,fields)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Yiuv {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->mapped s ->R s ->
(forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YRv _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaD(Y9B(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydd2 before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaD add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Yc5 copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YP _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Ytn F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yy sum=Yy copied).
{ change(Yy(Yl sum)=Yy copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YD7];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaD(Ydcz(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yz)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydd4 sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydd0 sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yz);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YQ _ _ _ _ Write(YQ _ _ _ _ Add(YQ _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaD commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Ypj in Return;subst finish.
destruct(Yc5 updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yaj updated _ _ _ _ _ _ _ _(YP _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QagO QT QCZ QU QbLr Q7r QaD QQw QaN QQ Qa6 Qab Qe8 QdT Qah Q43 Qaf Qao QJ Qbu Qaa QN QdC Qaz Qbv Qam.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target Ydcj[]move=Some receiver_balance_suffix/\
Ydcj receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QagP QbLp Qaiv Qaiu Qbo Qae Qad QcR Qfb QaU.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(Yi guestFn_acct_copy,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjF Qac.
Local Opaque Yh.
Theorem Yiuw {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->
(forall p args,YN p getter args ->YcF move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(YgK _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydcs en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YddM en pre R M Init Same Read At)as Before.
destruct(YddN en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YQ _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfuw u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdVq u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yz<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YQ _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Receiver.Yiuv s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(YjU _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yy F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QclV.
Module Q9A.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3Q Qcy QbP QT Qag Qav Qan Qaj QQ Qcz Qai Qaf QJ Qwh Qcn QaR QN QG Qb3P Qcu Qgc Qgn.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf QbP Qar QY QT QFQ QFt QU QTJ QbF QZ QaD QQ Qab QdB QJ Qwh Qb8g QcN Qb3q Qi5 Qae QaW Qcu.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QY QT QU QTJ QWn QbF QaD QQ Qab QdB QJ Qac Qah QCY Qcel QZi QcN QiL QKZ Qae Qbo QCI Qcu Qtn.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo Qvd Q75 QaR QiG Qys QbP QQ QN QT Qgx QFP QQM Qeg Qap QZ QbD Qaq QcN Qah QbM0 Qac QaV Qbu Qao QcR QJ Qaf Qaa Qfb QdT Qam Qab Qae Qad QU.
Import panProps.
Import Qci0 QMI Qse QUv Qod QuN Qci QdG.
Import HostMemory.
Import QbLq Q1Y QcGe Qdz QbKy Qic Qai QdB QlS QqS Qar QG.
Import QHN QM5 Q0z QMn QSy QZR QcjZ Qci4 Qck8 Qck7 Qcjk QtA Qxn QgJ QcN QYv QcVe Qcel Qcem Qb3Q Q1W Qu0 QclT QclU QMY QclV Qdu QdX Qaz QcGE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Definition fee_rows(tx log fence:word 64)(s:T):=Yei tx log s/\Ypb s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yo in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Ytw s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yo;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->fee_rows tx log fence(with_count rn s) ->fee_rows tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YJ<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
 
Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qdu.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\
Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yal _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yar _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yki).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YJ)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl
D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbN getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yal _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yar _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YerH getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y20 getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y20 getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaF dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yal _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yar _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YjW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YDL x z a v(proj1 Mx));[|exact Ev].
apply(YD1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yhw child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g YqG child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yar _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->Ybt en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows tx log fence s).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YDo s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YU0 s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym9 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:Ybt u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yeri en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyK en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yx8 en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns YvG tab key val value Mu
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After
ltac:(unfold YvG,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YPy u v value Mu(Y8Q u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(YZX en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeH(strlit "get_account")=true/\
FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb6 20 owns sender ->Yb6 20 owns recipient ->
(forall u,reached move en commit u ->Ybt u log) ->YbO bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yki).
assert(Below:w2n log+YJ<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YOz u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YgM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaO _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YRG en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YNd en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YQ _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl
D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yiuw en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbN _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Q9A.
Module QclW.
Import QclF QaD QCY QJq QTV Qgf QhD QkZ QCK Qse Qci2 Qdz.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap QciC QclS QcGn QcGo QcGe QbQW QZ QY QxN Qag Qcl4.
Section Creation.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Example after_read_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Y0U)YqC=true.
Proof. vm_compute;reflexivity. Qed.
 
Import QcI QfM.
Lemma creation_read_suffix raised(s t:S)child ret:YH child ->mapped s ->YF s child ->evaluate(Y0U,s)=(Ydy raised ret,t) ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->owns(n2w 88)(w2n bs+80-88) ->live_child_cache s ->transfer_fields s msg tx fence child owns ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->owns fence(w2n first-w2n fence) ->YuP tx log fence s ->Yax s ->YpJ s bs pl rows n bo arr tx log buf msg fence first ->
(forall v q,YaC t v q ->YaC s v q) /\
(live_child_cache t/\transfer_fields t msg tx fence child owns) /\
YuP tx log fence t/\Yax t/\YpJ t bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj t msg i=Yj s msg i) /\
forall a,Y68 tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix((Group&Cat) &Cold&Cache) (Rows&Link&Src&Dst)BL LX Fence Fees Links(w&kb&X&Bundle).
pose proof Group as(hp&os&fs&warm&H&A&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
set(Q:=fun x:S=>Yo x hp/\memaddrs x=memaddrs s/\be x=be s/\
Yj x child 112=Word msg/\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(YhrA Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P&Dom&Byte&Child&K).
unfold Q,Yo,Yj;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x(P&_);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ Cells(P' &Dom&Byte&Child&K).
unfold Yo in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+unfold Yj;rewrite(Cells _(YYc child Fr));exact Child.
+intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P&D&B&L&Keep).
assert(Keys:forall k,List.In k YqC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbI k _(Ybx k 5)Y0U(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world&item&_&Place&Before&_).
pose proof(Fits _ _ Prefix)as(_&_&Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia)
(Keys(strlit "ws")ltac:(cbn;tauto))Before Place)as(Z&_).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(Q9A.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX(Keys _(or_introl eq_refl))Fees)|].
split;[exact(YtM s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(YiUM s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X
H P A(conj(N.le_refl _)Max)D B Keys BL LX(fun a _=>Keep a)Bundle).
- split.
+intros i Fit;pose proof(Fits _ _ Owned);unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
+intros a(_&Hi&_);apply Keep;destruct Group as(_&_&_&_&_&_&_&_&BT&FM&_);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room F _ _).
all:exact(YbI _ _(Ybx _ 5)Y0U
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
+exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Keys(strlit "ws")ltac:(cbn;tauto))Cold Cache).
- refine(conj(YOz s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold Yj;rewrite Keep;
[exact Sa|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite Yq by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.
End QclW.
Module QclX.
Import QclF QwJ QkG QjN Qcg Qct QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav Qbg QaF Qaj QaN QQ QcH QaK Qdm Qdj Qe2 Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QclI QR4 QCY QJh QcN QiL QIG Qic Qcb Qe9 Qaa QM2 QN QG QdL Qae Qbo Qbf Qcu QcVf QvW QcGo QXE QYv QdX Qan QaA QbF Qar QaH QcGF QaR Qaq Qj3 QclM QclN Qb5 QbJl QclL QZ QcGq QjA QcGR QaF3 Qc7 QZi QcGe QclK Qdz QclR QcPo QCK Qse QJq QaD Qap QdB Qga Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account).
Import QcI.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth x fin:S)value key frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->wrapper_packet_origin start lower pre x msg packet ->reached QG.entry_call start YaY depth ->reached YaY depth pre x ->Yd8 cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya x(strlit "addr")key ->Yb6 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->Yax x ->YpJ x bs pl rows n bo arr tx log buf msg fence first ->live x ->transfer_fields x msg tx fence frame owns ->
(forall w q,YaC fin w q ->YaC x w q) /\
(live fin/\transfer_fields fin msg tx fence frame owns) /\
Yax fin/\YpJ fin bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj fin msg i=Yj x msg i) /\
forall a,Y68 tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub
Name Query Al Low W Bag(R&Cold&Cache) (Q&Link&Src&Dst).
pose proof(Yn _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&A&Max&BT&TF&FM&MF&_).
set(watch:=fun a=>Qaq.YB msg 176 a \/Y68 tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet).
{ intros a[[Lo Hi]|(Lo&Hi&_)];lia. }
assert(Inside:forall a,YB msg 176 a ->YB fence(w2n first-w2n fence)a).
{ intros a[Lo Hi];unfold YB;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len/\YB b len a).
{ intros a[A0|(_&_&SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub
Save Name Query)as Updates.
destruct(YiVD _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates(YiVF _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf&Rf&Kf).
destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns
D O U P Read Cut BL LX ltac:(lia)KeyEnd W(Y54 x bs tx msg fence first owns key(proj1 R)Al Low Query)Name(proj1 Rf) (Sub _ _(or_intror(conj eq_refl eq_refl)))Span Bag Cache)as(Cf&Pf&BagF&Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->Yj fin msg i=Yj x msg i).
{ intros i Fit;unfold Yj;apply Kf;left;unfold YB.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF(conj MsgKeep(fun a W0=>Kf a(or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value(or_intror(or_intror eq_refl))ProofBatch0118.QcGF.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }
split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F&Top&_);change(w2n frame+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yj;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key(frame+n2w 112)%w cap
D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb);split.
+exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.
End QclX.
Module QclY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3Q Qcy QbP QT Qag Qav Qan Qaj QQ Qcz Qai Qaf QJ Qwh Qcn QaR QN QG Qb3P Qcu Qgc Qgn.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf QbP Qar QY QT QFQ QFt QU QTJ QbF QZ QaD QQ Qab QdB QJ Qwh Qb8g QcN Qb3q Qi5 Qae QaW Qcu.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QY QT QU QTJ QWn QbF QaD QQ Qab QdB QJ Qac Qah QCY Qcel QZi QcN QiL QKZ Qae Qbo QCI Qcu Qtn.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo Qvd Q75 QaR QiG Qys QbP QQ QN QT Qgx QFP QQM Qeg Qap QZ QbD Qaq QcN Qah QbM0 Qac QaV Qbu Qao QcR QJ Qaf Qaa Qfb QdT Qam Qab Qae Qad QU.
Import panProps.
Import Qci0 QMI Qse QUv Qod QuN Qci QdG.
Import HostMemory.
Import QbLq Q1Y QcGe Qdz QbKy Qic Qai QdB QlS QqS Qar QG.
Import QHN QM5 Q0z QMn QSy QZR QcjZ Qci4 Qck8 Qck7 Qcjk QtA Qxn QgJ QcN QYv QcVe Qcel Qcem Qb3Q Q1W Qu0 QclT QclU QMY QclV Qdu QdX Qaz QcGE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QT QU Qb3n QbF Qan Qaj QaU QQ Qb3R Qab Qai QdB Qao QJ Qwh QcVe Q1W QcN Qic Qaa QaR QN QG Qbo QdX Qcu.
Import Q9A QcGF QcGE.
Open Scope N_scope.
Local Definition read_calls:=Eval vm_compute in call_closure 5000[]
(Qdu.callees(Yi guestFn_account_deployable)++Qdu.callees(Yi guestFn_get_account)++Qdu.callees(Yi guestFn_get_pre_state_account)).
Section Reads.
Variable getter:prog 64.
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check(Choice:YU4 getter):List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\
Qag.keeps_key journal_key read_member getter=true.
Proof. destruct Choice as[->|[->| ->]];vm_compute;split;reflexivity. Qed.
Theorem creation_read_fee(Choice:YU4 getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start getter en ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(read_count_check Choice)as Checked.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yal _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yar _ _(proj1 Checked)(getter,en)(proj1 Me)(proj2 Checked)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yki).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YJ)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGF.pre_getter_checked]) (fun s=>fee_rows tx log fence(with_count rn s))mid val _ _ _ Me Run Time
_ Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbN getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yal _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)Inside)as(Kb&_).
rewrite(Qag.Yar _ _(proj1 Checked)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YerH getter en call Choice(proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y20 getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y20 getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaF dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(Y0L input ctxt s0 k getter en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yal _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At)as(Kb&_).
exact(Qag.Yar _ _(proj1 Checked)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YjW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YDL x z a v(proj1 Mx));[|exact Ev].
apply(YD1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yhw child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g YqG child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yar _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- split.
+exact(Y7a getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)Choice Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem creation_read_region_fee(Choice:YU4 getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Qic.wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YerI en bs tx msg fence first owns ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BK KL Below(key&extra&Addr&Gr&Operand)Init Run Time Rows.
exact(creation_read_fee Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(fun b len=>owns b len \/extra b len)en mid val key D U P Nib Sponge Bl Arr Floor(QwJ.wrapper_under_output input ctxt s0 k lower getter en msg packet D Origin)Root Room(fun b len B=>or_introl(Sub b len B))BK KL Below Addr Operand(conj Gr(proj2 Init))Run Time Rows).
Qed.
End Reads.
End QclY.
Module QclZ.
Import QclF QwJ QkG QjN Qcg Qct QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav Qbg QaF Qaj QaN QQ QcH QaK Qdm Qdj Qe2 Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QclI QR4 QCY QJh QcN QiL QIG Qic Qcb Qe9 Qaa QM2 QN QG QdL Qae Qbo Qbf Qcu QcVf QvW QcGo QXE QYv QdX Qan QaA QbF Qar QaH QcGF QaR Qaq Qj3 QclM QclN Qb5 QbJl QclL QZ QcGq QjA QcGR QaF3 Qc7 QZi QcGe QclK Qdz QclR QcPo QCK Qse QJq QaD Qap QdB Qga Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account).
Import QciC QclW QclX Qny QcGn QP4 Qag QaK QuN QclS.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YFr(strlit "ev")))(Yi guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
 
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yl v=Yl u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->evaluate(Y0U,u)=(Ydy raised rv,v) ->P v.
Theorem creation_dispatch_entry raised(s t:T)msg key ret:mapped s ->YF s child ->Yan s child 112 msg ->Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->evaluate(YaI,s)=(Ydy raised ret,t) ->P s ->
(forall en fin v,reached YaI s(Yi guestFn_get_pre_state_account)en ->Yl en=Yl s ->Ya en(strlit "addr")key ->evaluate(Yi guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(Yhr7 raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yj arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yj x msg 32)Fa)Key)).
destruct(Yhr8 raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YQ _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YQ _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbI _ _(@YmU HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At(eq_trans EnFrame Fa)Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import Qcl4 QclY.
Import QcI.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth finish:S)raised v frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->wrapper_packet_origin start lower YaY depth msg packet ->reached QG.entry_call start YaY depth ->Yd8 cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(YaY,depth)=(Ydy raised v,finish) ->lower<=clock finish ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YF depth frame ->Yj depth msg 8=Word fence ->Yj depth fence 152=Word(n2w 0) ->Yj depth msg 24=Word(n2w 0) ->Yy7 depth msg ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->YuP tx log fence depth ->Yax depth ->YpJ depth bs pl rows n bo arr tx log buf msg fence first ->live depth ->transfer_fields depth msg tx fence frame owns ->
(forall w q,YaC finish w q ->YaC depth w q) /\
(live finish/\transfer_fields finish msg tx fence frame owns) /\
YuP tx log fence finish/\Yax finish/\YpJ finish bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj finish msg i=Yj depth msg i) /\
forall a,Y68 tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub
Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_&Link&_&key&Addr&Query).
destruct(Place key Addr)as(Al&Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,YaC s w q ->YaC depth w q) /\
(live s/\transfer_fields s msg tx fence frame owns) /\
YuP tx log fence s/\Yax s/\YpJ s bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj s msg i=Yj depth msg i) /\
forall a,Y68 tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Back& (L&F) &Fee&C& (w&kb&X&Bundle) &Keep&Band);split.
{ intros vv q Z;apply Back;exact(Yqc b a vv q Z(f_equal Yy(eq_sym E))(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E))). }
split.
2:{ split;[exact(YJG _ _ _ a b E Fee)|].
split;[exact(Ycc a b E C)|split].
- exists w,kb,X;exact(Y8R a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold Yj;rewrite(f_equal(@memory _ _)E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(Yirr a b bs tx msg fence first frame owns owns(proj1(proj1 L))Prefix(f_equal(@Yy HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E)
(f_equal(@be 64 HostMemory.HostMemory)E)F). }
destruct(YPE raised depth finish frame msg fence v(proj1 Md)Active(Ycg depth frame 112 Md Rec ltac:(lia)eq_refl)Link Env Empty Body)as(dispatch&ended&rv&ToBody&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame(fun u t _=>Exit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval(Exit depth dispatch Frame(conj(fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))))_).
- intros flag fa fb result MapA(Back& (L&F) &Fee&C&B&Words&Band)Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto)Fee C B)as(Rev&Next&Ft&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame)Active).
- exact(conj(Ycg dispatch frame 112 Ms Rec ltac:(lia)eq_refl)
(eq_trans(f_equal(fun x=>Yj x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>Yj x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>Yj x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read(Back& (L&F) &Fee&C&B&Words&Band).
pose proof(Yn _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(YaO _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C0&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key
D U P Nib Sponge Bl Arr Floor(QwJ.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source)
(Yn _ _ _ _ _ _ Root At)Room Sub BK KL LX Name Query(proj1 L)Read ltac:(lia)Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap
D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia)Room Span Sub Name Query Al Low
C B L F)as(Rev&Next&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
Qed.
End QclZ.
Module Qcla.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY Qdz QtA Qawy QcQ QLX Qr8 QaD Qxm QtH QEX QaH Qa9 Qb4G QaI QaxY Qas QaQ Qbq QaW Qtn.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVG Qie QJq QdF Qej Qer Qey Qai Qby QJ QaK QG Qaa Qcg QdB QaR QQO QmA QHN Qgf Qaq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yiux(entry opened head:S)bs tx msg fence first(owns:word 64->N->Prop):w2n msg+176<dimword 64 ->Yby entry msg ->
(forall a,YB msg 176 a ->memory opened a=memory entry a) ->
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj opened msg i) ->Yy7 opened msg ->(exists dst,Yj opened msg 32=Word dst/\Yb6 20 owns dst) ->Y7 head bs tx msg fence first owns ->Yby head msg/\Yy7 head msg/\
exists key,Yj head msg 32=Word key/\Yb6 20 owns key/\Y7 head bs tx msg fence first owns.
Proof.
intros Fit Order Keep Words Place(dst&Name&Query)Tables.
split.
- pose proof(Yrv entry opened msg ltac:(lia)Keep Order)as Warm.
unfold Yby,Yaa in*;unfold Yj in Words.
rewrite(Words 152 ltac:(cbn;auto)),(Words 160 ltac:(cbn;auto));exact Warm.
- pose proof(Words 32 ltac:(cbn;auto))as Target.
split;[exact(YII opened head msg Target Place)|].
exists dst;exact(conj(eq_trans Target Name)(conj Query Tables)).
Qed.
End Qcla.
Module Qclb.
Import QiT Qaf.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import QaJ Qvo QcJ QbJ QbZ Qxp Qa0.
Import FrameIterationWork QfN Qa1.
Import Qba Qde Qa3U.
Import QcW QbM QCW.
Import QmY Qamr QbpD Qbx Qcg QcM QaK Qaa QG QJ Qac Qiu.
Import Qckg.
Lemma Yiuy {F}(s t:state 64 F)rv:code s=Yh ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->clock t+2<=clock s.
Proof.
intros C E.
destruct(YaL YI driver s)as(k&K).
destruct(YahW _ _ _ _ E K)as(fin&j&Trace&_).
inversion Trace as[st Off|st y last h rest On Run Work More];subst.
- cbn[Yap eval Yc0 set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate.
- exact(Yito s t(Yc0 s)rv C E(prefix_entry s)On).
Qed.
End Qclb.
Module Qclc.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY Qdz QtA Qawy QcQ QLX Qr8 QaD Qxm QtH QEX QaH Qa9 Qb4G QaI QaxY Qas QaQ Qbq QaW Qtn.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVG Qie QJq QdF Qh6 Qej Qer Qey Qai Qby QJ QaK QG Qaa Qcg QdB QaR QQO QmA QHN Qgf Qaq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcla Qckk Qchr Qclb Qdt QQ Qaf Qcb QCK Qse Qt1 QfO Qnp QM5 Qod QaF Qb5 Qa8 Qaz QHN Qcu QgK Qad QcVo QxE.
Theorem creation_reservation input ctxt s0 k cut(entry after head finish:S)rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->YbY start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybt head log ->Yby entry msg ->
(forall a,YB msg 176 a ->memory after a=memory entry a) ->Yy7 after msg ->transfer_fields after msg tx fence child owns ->live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->ordinary_range_roots start(cut+1) ->ordinary_range_debits start(cut+1) ->Yei tx log head ->Ypb head tx fence ->
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj after msg i) ->YyO head dir(w2n tx) ->YKb head dir ->YF head child ->Yj head child 112=Word msg ->Ybg head child msg ->Yj head child 16=Word(n2w 0) ->ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields((Tables&_) &Cold&_)Roots Debits(Links&Journal)Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&Transfers&_).
destruct(Ycp _ _ _ U P)as(Up&Sp).
pose proof(Yiuy head finish rv(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Run)as Ticks.
destruct(Yiux entry after head bs tx msg fence first owns
ltac:(pose proof(w2n_lt packet);lia)Warm Keep Words Placement(proj2(proj2(proj2 Fields)))Tables)as(Order&Place&key&Name&Query&Owned).
assert(Low:w2n bs<=w2n Yz).
{ destruct Tables as(hp&_&_&_&_&_&Bound&Before&After&Fm&Mf&Top&_);lia. }
pose proof(YirW head bs pl rows n bo arr tx log buf msg fence first Base(YlR bs Low)LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj(Ycc head(Yc0 head)eq_refl Links)
(conj Cache(conj _(conj _(conj _(conj Roots Debits)))))))).
- intros ev E;unfold YF in E,Active;rewrite Active in E;injection E as<-.
split;[exact Handle|split;[exact Child|unfold Ybj;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world&kb&X&Bundle).
refine(YiVx input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At Up Sp(Yix _ _ Setters)Auth(Y4B start cut(cut+1)ltac:(lia)Transfers)ltac:(lia)_).
intros Root Fields2;exact(YiUQ head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.
End Qclc.
Module Qcld.
Import QclF.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY Qdz QtA Qawy QcQ QLX Qr8 QaD Qxm QtH QEX QaH Qa9 Qb4G QaI QaxY Qas QaQ Qbq QaW Qtn.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVG Qie QJq QdF Qej Qer Qey Qai Qby QJ QaK QG Qaa Qcg QdB QaR QQO QmA QHN Qgf Qaq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcla Qckk Qchr Qclb Qdt QQ Qaf Qcb QCK Qse Qt1 QfO Qnp QM5 Qod QaF Qb5 Qa8 Qaz QHN Qcu QgK Qad.
Import Qclc Qe9 Qb5t Qb5x QIG QJh Qjz Qdj QciC.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl4 QcI.
Definition creation_prepared(after:S)msg tx log fence frame wide(post:S):=YuP tx log fence post/\transfer_fields post msg tx fence frame wide/\
(forall i,i+8<=176 ->Yj post msg i=Yj after msg i) /\
(forall w q,YaC post w q ->YaC after w q) /\
forall a,Y68 tx log wide a ->memory post a=memory after a.
Section Sites.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
 
Definition replay_sites_for(ready:S->Prop)msg tx log buf dir floor fence first packet stop owns(after last:S) (frame:word 64):=let live:=Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->ready post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->~YzW head ->~YAy head ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).
Definition child_replay_sites:=replay_sites_for(fun _=>True).
End Sites.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->Yei tx log head/\Ypb head tx fence/\
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj after msg i) /\
(~YzW head ->~YAy head ->YyO head dir(w2n tx) /\YKb head dir/\
YF head frame/\Yj head frame 112=Word msg/\Ybg head frame msg/\
Yj head frame 16=Word(n2w 0)).
Theorem creation_replay_from_heads input ctxt s0 k(entry:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Yay after ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall p s,reached Yay after p s ->Ybt s log) ->Yby entry msg ->
(forall a,YB msg 176 a ->memory after a=memory entry a) ->Yy7 after msg ->transfer_fields after msg tx fence frame wide ->creation_launch_facts ->replay_sites_for start lower bo arr pl rows n bs ws(creation_prepared after msg tx log fence frame wide)msg tx log buf dir floor fence first packet stop wide after last frame/\
(forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->YzW head \/YAy head ->Yei tx log head/\Ypb head tx fence/\Yj head msg 32=Yj after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee&Untouched&Words&More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit&Cache&Ev&Handle&Link&Height).
pose proof(Yn _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite<-Init in Step.
exact(Step(Yn _ _ _ _ _ _ Root ToHead)U P Seeds Run Cut Room Base BL LX(Names _ _ ToHead)Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.
End Qcld.
Module Qcle.
Import QclF QclH QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Qci8 Qyd Qci9 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse Qci2 Qdz.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap QciC QclZ QvA QJq QQO QaF3 Qc7 QcQL Qan QdX Qcld Qcl4 Qcjk.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Import QcI.
Theorem creation_child_return(Post:S->Prop)input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YbO bs tx log bo arr floor ->wrapper_packet_origin start lower Yay after msg packet ->
(forall z,reached Yay after(Yi guestFn_modify_state_commit)z ->Ybt z log) ->reached QG.entry_call start Yay after ->opened_child_layout after frame ->Yj after frame 112=Word msg ->mapped after ->Ya after(strlit "msg")msg ->YF after frame ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->live_child_cache after ->transfer_fields after msg tx fence frame owns ->w2n packet+96<=w2n stop ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(YE bs)+59<=w2n tx ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Yj after msg 8=Word fence ->Yj after fence 152=Word(n2w 0) ->Yj after msg 24=Word(n2w 0) ->Yy7 after msg ->Yax after ->YpJ after bs pl rows n bo arr tx log buf msg fence first ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->YuP tx log fence after ->
(forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Post finish) ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->
(forall x h t hp,live_child_cache x ->transfer_fields x msg tx fence frame owns ->Yax x ->YpJ x bs pl rows n bo arr tx log buf msg fence first ->mapped h ->Yl h=Yl x ->table_heap_frame h t hp hp ->
(forall k,List.In k YiuP ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->Done t ->Post t) ->Post last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields
Span Nib Sponge Bl Arr Floor KeyEnd Cover EnvA EmptyA ZeroA Placement Links Bag BK KL FeeA PreparedSites PostFrame Matched.
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->Post last).
{ intros post To Ev Ac Live Ready.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_post_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Post input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(Yn _ _ _ _ _ _ To R)) (Yn _ _ _ _ _ _ Root To)Cut Ac Owned Room Ev Live(proj1(proj2 Ready))PostFrame(PreparedSites post To Ev Ac Live Ready)). }
pose proof Geo as(BL&LB&BA&AX&AF).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
assert(KeepFee:forall x y,live_child_cache x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->YuP tx log fence x ->YuP tx log fence y).
{ intros x y L Eq Dm B(F&St);exact(same_journal bs msg tx log fence first owns ltac:(lia)x y(proj1(proj1 L))Fence Eq Dm B F St). }
destruct(YfpD after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post Owned Room Ma Same(YbD _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)Initial).
+split;[exact(KeepFee after post Initial Same(YbD _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)FeeA)|].
split.
2:{ split;[intros i _;unfold Yj;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(Yqc post after w q Z(eq_sym Same)
(eq_sym(YbD _ _ _ _ At))(eq_sym(Qbg.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same(YbD _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)Fields).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaO _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(Yn _ _ _ _ _ _ Root Depth)as RootDepth.
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
destruct Layout0 as(_&_&rec&NameRec&Gap).
destruct(YE9 start depth(proj1 M0)RootDepth)as(_&current&NameCur&Bound).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem0.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl0.
rewrite Gl0,NameRec in NameCur;injection NameCur as<-.
assert(AtDepth:wrapper_packet_origin start lower YaY depth msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Depth))))))). }
assert(BagD:YpJ depth bs pl rows n bo arr tx log buf msg fence first).
{ destruct Bag as(w&kb&X&Old);exists w,kb,X.
exact(YBA after depth bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)
(conj Gl0(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq))))Old). }
assert(Gf0:(forall w q,YaC finish w q ->YaC depth w q) /\
(live_child_cache finish/\transfer_fields finish msg tx fence frame owns) /\
YuP tx log fence finish/\Yax finish/\YpJ finish bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj finish msg i=Yj depth msg i) /\
forall a,Y68 tx log owns a ->memory finish a=memory depth a).
{ pose proof(creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
depth finish raised v frame(w2n rec)D)as Step.
rewrite<-Init in Step.
refine(Step M0 U P Nib Sponge Bl Arr Floor BL ltac:(lia)KeyEnd AtDepth RootDepth Bound _ Rec Body ltac:(lia)Room Span Cover
_ _ _ _ _ BK KL(KeepFee after depth Initial Eq Dom Byte FeeA) (YHr after depth Eq Dom Byte Links)BagD(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth frame Initial Eq Dom Byte Fields)).
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YF;now rewrite Gl0.
- unfold Yj;now rewrite Mem0.
- unfold Yj;now rewrite Mem0.
- unfold Yj;now rewrite Mem0.
- exact(YII after depth msg ltac:(unfold Yj;now rewrite Mem0)Placement). }
destruct Gf0 as(Back& (Gf&Ff) &FeeF&LinksF&BagF&BankF&BandF).
assert(Live:YF finish frame).
{ unfold YF;rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaO _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(PostFrame done last End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YF handler frame)by(unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish handler Same Gf)as Current.
destruct(classic(YAf handler))as[Yes|No].
*destruct(Ycp _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
pose proof(Yn _ _ _ _ _ _ Root Entry)as AtHandler.
assert(TimeH:lower<=clock handler)by(pose proof(evaluate_clock _ _ _ _ Handler);lia).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Init;exact(Yae _ _ _ D)).
assert(Saved:YfpC handler handler msg).
{ destruct SavedBank as(bank&Local&Cell);exists bank;split;[exact Local|].
change(Yj(Yl handler)msg 48=Word bank);rewrite Same.
change(Yj finish msg 48=Word bank);rewrite(BankF 48 ltac:(lia)).
unfold Yj;rewrite Mem0;exact Cell. }
pose proof(proj1(proj1 Current))as(hp&os&fs&ws0&Ptr&Al&Max&_).
destruct(YiuR start handler done lower frame msg _ hp
M Base Up Sp AtHandler TimeH Rec L N Yes Handler Saved Ptr Al Max)as(Framed&Keeps).
exact(Matched finish handler done hp Gf Ff LinksF BagF(path_mapped _ _ _ _ M AtHandler)Same Framed Keeps(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M Base Up Sp AtHandler TimeH Rec L N Yes Handler(proj2(proj2 Current)))).
*assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9a depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact Active|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(conj EnvA EmptyA).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post Owned Room(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(YbD _ _ _ _ At).
- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(Yqc depth after w q(Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(Yqc post finish w q Z(eq_sym Same)_ _).
- rewrite Df,Dom;exact(eq_sym(YbD _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qbg.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity(Yj finish msg i);[unfold Yj;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold Yj;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(YbD _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qcle.
Module Qclf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qba Qbx Qa1 QaK Qcg QaE QJ Qac QN Qat QiT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import Qiu.
 
Theorem Yiuz {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->Live s ->
(forall x y j,(exists pre,Qbx.driver_prefix s pre/\live_history Live s pre/\Yam Yap pre=true/\x=dec_clock pre) ->reached driver s YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some j ->lower<=clock y ->Live x ->
(eval y Yap=Some(ValWord(n2w 0)) ->Result y) /\(Yam Yap y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 Step Run Time;destruct(YaL YI driver s)as(k&W).
destruct(YahW s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qbx.driver_prefix s u ->live_history Live s u ->reached driver s Yb7 u ->(eval u Yap=Some(ValWord(n2w 0)) ->Result u) ->(Yam Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact(Before Off)|].
destruct(YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBh _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl))))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter(More On)L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yi0R Live s) (YaxJ s));[cbn[Yc0 Yap eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;discriminate|intros _;exact(Lf s(Yc0 s)eq_refl L0)].
Qed.
End Qclf.
Module Qclg.
Import QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(YfX,Ya0(dec_clock x))=(None,a) ->evaluate(QdY.epilogue_call,a)=(None,ep) ->evaluate(YfN,ep)=(None,b) ->eval(YcQ(dec_clock x)b(strlit "done"))Yap=eval x Yap.
Proof.
intros Sel Epi Arm.
pose proof(YeJ(strlit "go") (YfX,Ya0(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdY.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (YfN,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcQ(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcQ;cbn[set_locals locals];rewrite YcLT;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(YgA(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
exact Guard.
Qed.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
 
Definition terminal_sites(s:S)(Result:S->Prop):=forall pre a b ep,Qbx.driver_prefix s pre ->live_history G s pre ->Yam Yap pre=true ->lower+1<=clock pre ->G pre ->reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->Yl a=Yl pre ->G a ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->evaluate(QdY.epilogue_call,a)=(None,ep) ->evaluate(Yo9,ep)=(None,b) ->Result b.
Theorem ordinary_terminal(s t:S)rv(Result:S->Prop):mapped s ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
(forall x y,Yl y=Yl x ->Result x ->Result y) ->terminal_sites s Result ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros M Init(Finish&Other)Gf Last Run Time.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
apply(Yiuz G Result s t rv lower Lf Gf Init);[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YeL _ On0)as(w&_&_&Pos);lia. }
destruct(YiTY driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Sel&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:YdE G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
split.
+intro Off.
destruct(Yevr mid fin Done0 End)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*eapply(Gf fin);[reflexivity|].
exact(Last pre mid fin ep Prefix History On0 Above(Lf(dec_clock pre)pre eq_refl Before)Site Done0 Frame(Lf _ _ Frame Before)End Cut Epi Root).
*rewrite(child_guard_unchanged pre mid ep fin Sel Epi Arm)in Off.
destruct(YeL _ On0)as(w&Test&NZ&_);rewrite Off in Test;injection Test as<-;contradiction NZ;reflexivity.
+destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
*intro On;destruct(YeL _ On)as(w&Guard&Pos&_).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(Yis4 s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(YeK a op/\Ycl a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(YgM a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Yar _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[|intros _;eapply(Lf out);[reflexivity|exact Next]].
intro Off.
set(z:=YjN(dec_clock pre)out pc)in*.
assert(Go:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals pre)(strlit "go")).
{ unfold z,YjN.
do 3(rewrite Yh4V by discriminate).
rewrite(YfS0(strlit "go")YA eq_refl _ _ _ Body Logic.I).
unfold a;cbn[Ybk Ya0 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yap=eval pre Yap)by(unfold Yap;cbn[eval];now rewrite Go).
destruct(YeL _ On0)as(w&Test&NZ&_);rewrite Guard,Test in Off;injection Off as ->;contradiction NZ;reflexivity.
Qed.
End Driver.
End Qclg.
Module Qclh.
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
Import QlS QcI Qjp QfM Q2F Qfo QEP Qar QBg Qr8 Qn9 QaD Qb9 Qfm QZe Qpf Qid QyH QeN QaR Qaq Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QJq QhD QZ4 Qaz Qla QcY8 QdY QcZA Qcu Qgf Qdz Qckv QQ.
 
Lemma Yiv0(a:S)bs pl rows n bo arr tx log buf msg fence first frames:w2n bs<=w2n(YE bs) ->w2n bs<=w2n log ->YfG bs pl rows n bo arr tx log buf msg fence first a frames ->YpJ a bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Low Before(Cache0&Loc&_&address&lo&prior&Min&R&Fl&Gap).
assert(Empty:YfG bs pl rows n bo arr tx log buf msg fence first a[]).
{ split;[exact Cache0|split;[exact Loc|split]].
- intros _ w i C p r I;contradiction.
- exists address,lo,prior;split;[exact Min|split;[exact R|split;[exact Fl|]]].
intros hp q H Ready Reg b k c l[(Res&p&r&I&_)|Live]Seg;[contradiction|].
exact(Gap hp q H Ready Reg b k c l(or_intror Live)Seg). }
destruct Cache0 as(world&item&Gaps&Place&Cache&Group).
assert(Apart:Yfal world item bs).
{ pose proof(Yla a world bs item Cache Place).
intros p len[(-> & ->)|Seg];unfold YV;[lia|].
destruct(Gaps p len Seg)as([L|L] &_);lia. }
exists world,(YE bs),(Yn0 a[]).
refine(YJa a bs pl rows n bo arr tx log buf msg fence first[]world item _ Empty _ _ Before _).
- eexists;split;[exact Group|intros p r I;contradiction].
- eexists;split;[exact Group|intros p r I;contradiction].
- refine(YPq a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len T;specialize(Apart p len T);unfold YV in*;lia.
Qed.
Lemma Yiv1(a ep:S)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped a ->w2n bs<=w2n(YE bs) ->YbO bs tx log bo arr floor ->Yax a ->YfG bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(QdY.epilogue_call,a)=(None,ep) ->creation_restore_input bs pl rows n bo arr tx log buf msg fence first ep.
Proof.
intros M Low Bounds Links Head Run.
split;[exact(proj1(Y97 a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Bounds Links Head Run))|].
destruct(Yiv0 a bs pl rows n bo arr tx log buf msg fence first frames Low ltac:(pose proof(proj1 Bounds);lia)Head)as(ws&kb&X&Bundle).
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp&Pin).
pose proof(YiaM stamp a ep bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Pin)as Post.
exists ws,kb,X;exact(proj1(Y6L bs pl rows n bo arr tx log buf msg fence first ws kb X stamp ep Post)).
Qed.
End Qclh.
Module Qcli.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import HostMemory.
Import Qcl1 Qcl0 Qckw Qclh Qdz Qid QdY Qvd QcZA QaD QY Qckv Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaA Qgf QcI Qb4L QfM Qb6 Qqz QbpG Qar Qdz QSK QxL Qba Qaj QcM QaD Qbx Qa1 QQ QaK Qcg Qab QJ Qac Qfm Qb8k Qiu Qie QcZ8 Qid QcZ9 Qpq QN QG Qae Qcu QdY Qb8n.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb8l Qb5 Qap Qjk Qms Qtf QY QuS QcN Qcr.
Import QcYt QbF QaA Qar QcYu QfO QcZD QcZF Qxq Qb4G QcZI QOZ QHa QJ Qao QaF QcZJ.
Section Driver.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Geo:YbO bs tx log bo arr floor.
Lemma Yiv2(s t:S):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Yo9,s)=(None,t) ->Data s ->Data t.
Proof.
intros M Owned Room Run(Live&Reg&key&wide&Cell&Tables&Query);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Yo9=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yar k(fun _=>false)_(Yo9,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YOc _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- refine(Yiu0 _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t hp hp Heap _ Live).
intros k[<-|[<-|[<-|[<-|[]]]]];apply Keys;reflexivity.
- split.
+refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap _ _);apply Keys;reflexivity.
+exists key,wide;split;[unfold Yj;now rewrite Mem|split;[|exact Query]].
destruct Heap as[H T Align Size BG TG D B Older].
exact(YFN s t bs tx msg fence first _ _ wide Tables H T Align Size BG TG D B Older).
Qed.
Lemma Yiv3(x ep:S)frames:mapped x ->Yax x ->YfG bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(QdY.epilogue_call,x)=(None,ep) ->Yj ep msg 32=Yj x msg 32.
Proof.
intros M Links H Run;pose proof Geo as Bounds.
destruct(Y9Q x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory ep=memory x). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Y8x x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(YLa e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Ycc x e Fe Links)Bounds Live W)as(_&_&High&_&Groups).
pose proof(Yf44 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first
Live Groups 32 ltac:(lia))as K.
unfold Yj in K|-*.
rewrite(f_equal(@memory _ _)Fl:memory ep=memory last),K,(f_equal(@memory _ _)Fe:memory e=memory x);reflexivity.
Qed.
Lemma Yiv4(a ep:S)frames:mapped a ->w2n bs<=w2n(YE bs) ->Yax a ->YfG bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(QdY.epilogue_call,a)=(None,ep) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YyO a dir(w2n tx) ->Ybs a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->install_key bs msg tx fence first a ->Data ep.
Proof.
intros M Low Links Storage Run Cover Room Keep RegA(key&wide&Cell&R&Q).
pose proof(Yiv3 a ep frames M Links Storage Run)as Eq.
assert(Reg:Ybs ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
{ pose proof Storage as(_&_&_&address&lo&prior&Min&State&Floor&Gap).
assert(Active:YjM a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p T;exact(N.le_trans _ _ _ Min(Floor p T))]. }
exact(Yiba bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room M Links Geo Storage Run(Yibg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K))
(Yicp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address M Links Geo Active(proj2 RegA)Keep))RegA). }
split;[exact(Yiv1 a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Low Geo Links Storage Run)|].
split;[exact Reg|exists key,wide;split;[exact(eq_trans Eq Cell)|split;[|exact Q]]].
exact(proj2(proj2(Y97 a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Geo Links Storage Run))wide R).
Qed.
End Driver.
End Qcli.
Module Qclj.
Import QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde.
Import Qclg Qcli Qcl1 Qcl0 Qckw QcjR Qu6 Qlz Qid Qj3 Qjk Qie QcjB QK9 Qar QaA QbF Qdz Qaz QY Qb0 QbV.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbO bs tx log bo arr floor.
Lemma root_return_frame(s t:S):Yl t=Yl s ->Data s ->Data t.
Proof.
intros Frame(Pre&R&key&wide&Cell&T&Query).
split;[exact(Yitz _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t Frame Pre)|split].
- exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exists key,wide;split;[unfold Yj;now rewrite(f_equal(@memory _ _)Frame:memory t=memory s)|].
exact(conj(YuU s t bs tx msg fence first wide Frame T)Query).
Qed.
Definition last_target(s:S):=forall pre a b ep,Qbx.driver_prefix s pre ->live_history G s pre ->Yam Yap pre=true ->lower+1<=clock pre ->G pre ->reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->Yl a=Yl pre ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->evaluate(QdY.epilogue_call,a)=(None,ep) ->evaluate(Yo9,ep)=(None,b) ->exists key,Yj s msg 32=panSem.Word key/\Yj pre msg 32=panSem.Word key.
Lemma terminal_from_heads(s:S):mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target s ->terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s Data.
Proof.
intros M Low Base(Heads&_)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key&HeadWord&Now).
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(Yiv2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
ep b(YQ _ _ _ _ Epi Ma)Owned Room Root _).
refine(Yiv4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
a ep((ev,rec)::tail)Ma Low(Ycc pre a Eq Caller)
(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))Epi Base Room(Yze pre a dir(w2n tx)Eq(Y5f _ _ _ _ _ Cover)) (proj1 Ga)_).
exists key,owns;split;[unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory a=memory pre)|].
exact(conj(proj1(proj1 Ga))(Query key HeadWord)).
Qed.
Theorem active_root_data(s t:S)rv:mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Data t.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
s t rv Data M Live Sites root_return_frame(terminal_from_heads s M Low Base Heads Key)Run Cut).
Qed.
End Driver.
End Qclj.
Module Qclk.
Import QZ QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde.
Import Qclg Qcl1 Qcl0 Qckw QcjR Qu6 Qlz Qid Qj3 Qjk Qie QcjB QK9 Qar QaA QbF Qdz Qaz QY Qb0 QbV Qclj Qcli Qap Qvd Qag.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbO bs tx log bo arr floor.
Theorem Yiv5(s t:S)rv:mapped s ->Data s ->(~YzW s ->~YAy s ->Data t) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Data t.
Proof.
intros M Initial Sites Run.
pose proof(root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Geo)as Same.
destruct(YaL YI driver s)as(k&Work).
destruct(classic(YzW s))as[Stopped|More].
{ destruct(proj2(YexP s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E Initial).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(Same fin t Back(Yiv2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo ep fin Me Owned Room Root(Same s ep E Initial))). }
destruct(classic(YAy s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(Yexd s t rv k Data M Ready Run Work Same _ _ Initial)).
- intros x y Mx Root;exact(Yiv2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Pre&Re&key&wide&Cell&Tables&Query).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(YtI en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&MF&FH&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(Yiu0 _ _ _ _ _ _ _ _ _ _ _ _ _ Geo en last hp hp Frame _ Pre).
intros name Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar name helpers _(YmF,en)(proj1 Me)_ _ _ Body);destruct Member as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity.
+split.
*refine(YgM en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
*exists key,wide;split;[unfold Yj;rewrite Words by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);exact Cell|split;[|exact Query]].
destruct Frame as[H T Align Size BG TG X Y Older].
exact(YFN en last bs tx msg fence first _ _ wide Tables H T Align Size BG TG X Y Older).
Qed.
End Driver.
End Qclk.
Module Qcll.
Import QgK Qgf QcfS.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb3 QY QaF Qcg QdB QcPp Qj3 QkG QkN Qct QN Qaq Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qckf QciC QbF QaA QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qt1 QcjB Qse QkO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuI Quv Qup Qus QwJ QdX QciF QYw QmA QdW Qas QuN QfO QciD QcjR Qb5x Qb5t Qlz Qckj QrC QYl Qnp Qcgr Qckk Qclk Qclj Qcl1 Qfo.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygl start driver s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->w2n(YE bs)+64<=w2n arr+128 ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~YzW s ->~YAy s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
(YzW s \/YAy s ->Data s) ->Data t.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(YzW s \/YAy s))as[Early|Later].
{ refine(Yiv5 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map(Before Early)_ Run).
intros A B;exfalso;tauto. }
assert(A:~YzW s)by tauto.
assert(B:~YAy s)by tauto.
assert(BKey:w2n bs<=w2n(YE bs)).
{ pose proof(proj1(proj1 Live))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
pose proof(YlR bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&Incl&Base&W&Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_&_& (_&WordAt) &_) &_).
destruct(Init A B)as(_&_&_&_&_&Dest&_).
destruct Dest as[(key&_&_&Field)|(_&key&w&Field&_)];exists key;exact(conj Field(eq_trans WordAt Field)). }
destruct(active_root_data start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads
Key Run Cut)as(Undo& (Tables&Reg) &Install).
exact(conj Undo(conj(conj(Yej t bs tx msg fence first owns wide Tables Incl)Reg)Install)).
Qed.
End Driver.
End Qcll.
Module Qclm.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla Qcez QclA QclB QiG Qae QiL Qgf QaA Qar QY QT QU QT0 Qdz QOm QcGP QcGE QcGO Qav QbF Qan QZ Qaj QaD QQ QcGB QDD Qab Qai QbQT QcGr QdB QJ QaV Qac Qah QZi QcGN QCR QcGH QcN QKZ QcGC Qic QiI Qb3o QcGF Qaa QaR Qaq QhQ QG Qaz QdX QaN Qdm QcH QCK QcGe QcGs Qbo Qvd QQO.
Import Qcl4 Q9A.
Local Abbreviation body:=(Yi guestFn_increment_nonce).
Theorem marked_nonce_fee input ctxt s0 k lower(entry s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbO bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Qic.wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ybt entry log ->let call:=YtH(strlit "increment_nonce")[Var Local(strlit "target")]in
reached creation_body entry call s ->lower<=clock t ->Yhpl s bs tx msg fence first owns ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(call,s)=(None,t) ->YuP tx log fence s ->YuP tx log fence t.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect(Lo&End&Hi&Tx&Lim)BK KL Origin Root Room Names
call At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Ev Fee.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as M.
rewrite Target in Cell;injection Cell as<-.
destruct(Y58 s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet))by(exact(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcH.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
change(lower<=clock fin)in Time.
assert(Sub:forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size B;left;exact(Protect b size B)).
refine(YJG _ _ _ fin(set_locals(locals s)fin)eq_refl _).
refine(YiuG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide en fin v M Execute(conj Cold(conj Ren(YJG _ _ _ s en eq_refl Fee)))_ Room _ ltac:(lia)_ _).
- apply Sub;right;auto.
- apply Sub;left;right;auto.
- intros u z value GAt Arg(C&Reg&Fees)Run.
pose proof(Yn _ _ _ _ _ _ Visit GAt)as Inner.
pose proof(Yn _ _ _ _ _ _ Root Inner)as Path.
pose proof(YaO _ _ _ _ GAt)as T;rewrite Execute,Run in T;cbn[snd]in T.
assert(O:Qic.wrapper_packet_origin start lower(Yi guestFn_get_account)u msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&Cut&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj Cut(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Inner))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)u z value key
D U P Nib Sponge Bl Arr Floor O Path Run ltac:(lia)Room ltac:(intros;contradiction)Sub ltac:(intros;contradiction)
(Arg key Addr)Operand Reg C)as(C1&R1&_).
refine(conj C1(conj R1(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide u z value key
D U P Nib Sponge Bl Arr Floor _ Path Room Sub BK KL ltac:(lia) (Arg key Addr)Operand Reg Run ltac:(lia)Fees))).
destruct O as(o&l&ret&V&E&Ex&Cut&N&Hp&Earlier);exists o,l,ret.
pose proof(evaluate_clock _ _ _ _ Ex)as Bound;change(clock ret<=clock o-1)in Bound.
refine(conj V(conj E(conj eq_refl(conj _(conj N(conj Hp Earlier))))));lia.
- intros u z value CAt Arg(C&Reg&Fees)Run.
pose proof(Yn _ _ _ _ _ _ Visit CAt)as Inner.
pose proof(YlU creation_body entry _ u log(proj1 Me)ltac:(split;reflexivity)Inner Names)as N.
pose proof(proj1 Reg)as(h&os&fs&warmRows&Ptr&_).
exact(proj2(proj2(commit_journal u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ Me Inner) (Arg key Addr)Operand Sub Room Lo ltac:(lia)ltac:(lia)ltac:(lia)N Reg(conj(proj1 C) (ex_intro _ h(conj Ptr(YOo u bs tx msg fence first wide fence h(proj1 Reg)Ptr(proj2 C)))))Run Fees))).
Qed.
End Qclm.
Module Qcln.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qeb QaA Qgf QbI QaB Qar QY QT QU QOm Qb3n QbF QQ Qvd QbQT Qj0 Qac Qah Qb8g QcN QiL QiI QaR QN Qas QaQ Qbq QaW Qay Qcu.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Import HostMemory.
Import Qcl4 QcjY QaD.
Theorem Yiv6(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YerI s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->YuP tx log fence s ->YuP tx log fence t.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybn s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(YdZ 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(YdZ 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Ypj in Tail;subst t.
destruct(Ylk s mid 56 "addr" tx(Yx stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yx stored)).
{ change(Yj(Yl en)tx 56=Word(Yx stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
destruct(YJG _ _ _ s en Entry Links)as((L&J) &St).
apply(YJG _ _ _ fin(empty_locals mid)Exit).
destruct(Yit6 en fin bs tx msg fence first wide log(Some false)spec(Yx stored)key(n2w 1)value G
Member ltac:(cbn;tauto)Cell Me Dst K V E
ltac:(left;apply Base;left;left;right;auto)ltac:(left;apply Base;left;left;left;right;right;right;left;right;auto)J St)as(J1&St1).
split;[split;[|exact J1]|exact St1].
exact(Yf3v en fin bs tx msg fence first wide false spec(Yx stored)key(n2w 1)value G
ltac:(left;apply Base;left;left;left;left;auto)ltac:(left;apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Cell Me Dst K V(proj1 Query)(proj2 Query)E).
Qed.
Theorem Yiv7(en s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YhpI en bs tx msg fence first owns ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->YuP tx log fence s ->YuP tx log fence t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YhpM en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y58 s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yi guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Ygb s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YFN s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:YerI call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(YdY call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(YJG _ _ _ fin(set_locals(locals s)fin)eq_refl).
exact(Yiv6 call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute(YJG _ _ _ s call eq_refl Links)).
Qed.
End Qcln.
Module Qclo.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla Qcez QclA QclB QiG Qae QiL Qgf QaA Qar QY QT QU QT0 Qdz QOm QcGP QcGE QcGO Qav QbF Qan QZ Qaj QaD QQ QcGB QDD Qab Qai QbQT QcGr QdB QJ QaV Qac Qah QZi QcGN QCR QcGH QcN QKZ QcGC Qic QiI Qb3o QcGF Qaa QaR Qaq QhQ QG Qaz QdX QaN Qdm QcH QCK QcGe QcGs Qbo Qvd QQO Qclm Qcln Qcl4 Qcjk.
Theorem creation_prefix_fee input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbO bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YCe entry bs tx log msg fence first owns ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->Yl call=Yl s ->let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
reg entry ->YuP tx log fence entry ->YuP tx log fence call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds BK KL Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Path Cut Frame reg Init(Fee&St).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yhpb entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ Ye5 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3D.YSE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
assert(Rz:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YgM entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj(proj1 Init)(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(YhqH entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(same_journal bs msg tx log fence first owns ltac:(lia)entry z(proj1 Init)ltac:(apply Included;left;right;auto)Data Dom Byte Fee St)as AtZFee.
pose proof(Yiv7 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Mz Rz Key Data Dom Byte Named Execute AtZFee)as Marked.
refine(YJG _ _ _ s call Frame _).
exact(marked_nonce_fee input ctxt s0 k lower entry marked s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Bl Arr Floor Included(conj Lo(conj End(conj Hi(conj Tx Lim))))BK KL Origin Root Room Names(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Inc Marked).
Qed.
End Qclo.
Module Qclp.
 
Import QceZ Qcec Qlz Qab QuE Qdo.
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
Import Qij QT Qag Qe5 Qf5 Qcc QZ QbD Qap QaF QaD QbG QaU QQ QdG QJ Qac Qny QhD QvA QqA QoF QN QbAF QlO QxC Qae.
Open Scope N_scope.
Import Qm1 Qla Qas.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QFP Qa2 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis YinE:forall x y,Yl y=Yl x ->Step x ->Step y.
Hypothesis Yirz:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k(strlit "journal_n"::strlit "ws"::Yrf) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma Yiv8(s t:S)ev rec ret:mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->Step z) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YinE z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YtI st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(YinE u before Res).
refine(Yirz st u Mst D Byte _(fun a Bound=>Words a ltac:(lia))
(YinE z st Hst(Keep en z _ Site Entry B eq_refl))).
intros k[<-|[<-|K]].
+exact(YbI(strlit "journal_n")_(Ybx(strlit "journal_n")5)YmF
ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+exact(YbI(strlit "ws")_(Ybx(strlit "ws")5)YmF
ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJV _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(YinE last t End).
refine(Yirz before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(Yl before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YQ _ _ _ _ B Men).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YQ _ _ _ _ Hand).
change(mapped(Yl handler));rewrite S0;exact(YQ _ _ _ _ B Men).
Qed.
End Start.
End Qclp.
