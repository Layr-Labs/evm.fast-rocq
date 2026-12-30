From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0042 ProofBatch0026 ProofBatch0025 ProofBatch0046 ProofBatch0009 ProofBatch0030 ProofBatch0019 ProofBatch0044 ProofBatch0045 ProofBatch0004 ProofBatch0013 ProofBatch0015 ProofBatch0022 ProofBatch0043 ProofBatch0005 ProofBatch0001 ProofBatch0035 ProofBatch0023 ProofBatch0027 ProofBatch0038 ProofBatch0036 ProofBatch0006 ProofBatch0024 ProofBatch0008 ProofBatch0011 ProofBatch0018 ProofBatch0034 ProofBatch0037 ProofBatch0033 ProofBatch0012 ProofBatch0003 ProofBatch0007 ProofBatch0039 ProofBatch0016 ProofBatch0028 ProofBatch0029 ProofBatch0040 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0021 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.

Module QdE.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Definition Ylw {F}(s:state 64 F)frame :=
exists sp fp,Yj s frame 208=panSem.Word sp /\Yj s frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\YU8 sp fp.
Local Opaque guestAst.
End QdE.

Module Qfc.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbK QfD QAf Q2J Qvm Qai QbG Qaw Qjm QA5 QdE Qft QZK QiX QbF QY QbB QcQ QDD QU QZ QaQ QbD QmU QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap QgB.
Definition opened_child_layout {F}(t:state 64 F)child:=
YG child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Theorem Y1z input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YnZ x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->Ylw t child /\ opened_child_layout t child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
set(en:=set_locals ls(dec_clock x))in *.
assert(Visit:reached QG.entry_call start YfI en).
{ eapply reached_child;[exact Site|unfold YnZ;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YX9 en t _ Run)as Strict.
pose proof(Y3X start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg /\Ya en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Y8j in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye4 v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & msg & Arg & Msg).
destruct(YbAb start x msg C Site Arg)as(proc & Clock & At & Ptr & _).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YbMu start proc msg(lower+1)M(YQQ start(lower+1)M B U P)
ltac:(lia)At Ptr)as Extent.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI en(strlit "ev")D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj en msg 120)as[len]eqn:L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YFz en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Length.
destruct(YiQb en t parent(n2w 0)msg fp sp len g bank _ Me Empty Ev Cur Kind Msg Fp Sp
Order(or_introl Gap)Room L Length G Bank Run)as(rec & E & Active & X & Y).
injection E as <-;split;[exists sp,fp;unfold YU8;auto 7|].
assert(Arena0:YaHh en)by(exists fp,sp;auto 7).
destruct(YaPM en t _(proj1 Me)Arena0 Run)as(f & Eq & Record);injection Eq as <-.
destruct(YRU en t parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap)Room L Length G Bank Run)as(f & _ & Eq & _ & _ & _ & _ & _ & Rec).
injection Eq as <-;split;[exact Record|split;assumption].
Qed.
End Qfc.

Module Qre.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
Lemma YgWA {F}(s t:state 64 F)p name args ps callee tail child:
code s=Yi ->
prefix_target(Yoz name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP Yi name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->
evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->
exists caller ls rt opened after last,
reached p s(DecCall(strlit "child")One name args tail)caller /\
QJ.entry_call caller name args callee ls rt /\
reached p s callee(set_locals ls(dec_clock caller)) /\
evaluate(callee,set_locals ls(dec_clock caller))=(Some(panSem.Return(ValWord child)),opened) /\
reached p s tail after /\Yl after=Yl opened /\Ya after(strlit "child")child /\
evaluate(tail,after)=(Some(panSem.Return(ValWord child)),last) /\memory t=memory last.
Proof.
intros C Prefix D Check Run;destruct(YgP _ _ _ _ Prefix _ _ _ _ _(reached_root p s)Run)
as(b & z & Path & At & _ & E).
destruct(YrI _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(eq_trans(YlG _ _ _ _ At)C)as Cb.
pose proof(Yai _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(Ye4 v(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YauT 12(strlit "child")tail Check after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(YYy _ _ _ _ _ _ _ _ E);lia).
exists b,ls,sh,mid,after,last;split;[exact At|split;[exists vs;auto|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Ptr|split;[exact Exec|]]]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory z)in M;rewrite M.
exact(YbCT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
Definition YhgY {F}(start:state 64 F)lower tail:=
forall s t frame,
reached QG.entry_call start tail s ->Ya s(strlit "child")frame ->
Ylw s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->Ylw t frame.
Lemma Yaqo {F}(s t:state 64 F)frame:
memory t=memory s ->Ylw s frame ->Ylw t frame.
Proof. intros M(sp & fp & X & Y & Bound & A & O);exists sp,fp;unfold Yj in *;rewrite M;auto. Qed.
Definition YctM {F}(start:state 64 F)lower:=
forall s t frame,reached QG.entry_call start Yax s ->Ya s(strlit "child")frame ->
opened_child_layout s frame ->Ylw s frame ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->Ylw t frame.
Theorem Ygue input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
YctM start lower ->
forall s t frame,reached QG.entry_call start Ycl s ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->Ylw t frame.
Proof.
intros D start Prior Saved ProcessTail.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
intros s t frame At Run Time.
destruct(YgWA s t _ _ _ _ _ _ frame(YN _ _ C _ _ At)
process_open_site Y8j(proj2 child_return_checks)Run)
as(b & ls & rt & mid & after & last & Visit & Enter & Open & Body & Post & M & Ptr & Tail & Last).
pose proof(YBe _ _ _ _ Open)as Before;rewrite Run,Body in Before;cbn[snd]in Before.
pose proof(YBe _ _ _ _ Post)as After;rewrite Run,Tail in After;cbn[snd]in After.
destruct(Y1z input ctxt s0 k b ls rt mid frame lower D Prior Saved
(Yn _ _ _ _ _ _ At Visit)Enter Body ltac:(lia))as(Packet & Layout).
apply(Yaqo last t frame Last).
exact(ProcessTail after last frame(Yn _ _ _ _ _ _ At Post)Ptr
ltac:(change(opened_child_layout(Yl after)frame);rewrite M;exact Layout)
(Yaqo mid after frame(f_equal(@memory _ _)M)Packet)Tail ltac:(lia)).
Qed.
End Qre.

Module Qez.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.


Example system_entry_after_state_init:
forallb(cut_entry Yd6 YHq YLF)(functions guestAst)=true /\
Ye0 Yd6 YHq YLF QG.entry_call=true /\
Ye0 Yd6 YHq YLF(Yh guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem YcUj {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yec st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YaG(w2n buf+64)(globals st).
Proof.
intros M Base Site.
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(Ye1x start _ last v M Base E Run)as(buf & Key & Floor).
exists buf;auto.
Qed.



Import Qq2 Q4U Qwl QaQ Qdy Qbz Qac Qre.
End Qez.

Module Qcs.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import QaUm QiO ProtectedGlobal Qah Qax Qct Qlb Qd8 QaS Qdg QcI.
Definition YaD:=strlit "mpt_nib_scratch".
Definition Yb4g:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32)].
Definition Ycs6:=Seq YbKn(Seq YbKo Ybhq).
Theorem YcpE {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix Yb4g(Seq(Yk2 YaD 64)Ycs6),s)=(Some(panSem.Return ret),t))in E.
pose proof(Yc6m Yb4g _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result Yb4g hp(globals s))as[buf gs].
destruct First as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(YaB(Yk2 YaD 64)Ycs6 u t ret eq_refl Tail)as(b & Alloc & Rest).
destruct(Yr6 u b YaD 64 buf Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(nh:=Yaa buf(n2w 64))in *.
assert(Hb:Yo b nh)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaB YbKn _ b t ret eq_refl Rest)as(v & Hash & Next).
destruct(Yr6 b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh & Vh & _ & Gv).
set(kh:=Yaa nh(n2w 40))in *.
assert(Hv:Yo v kh)by(unfold Yo;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaB YbKo _ v t ret eq_refl Next)as(z & Key & End).
destruct(Yr6 v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk & Zk & _ & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)Ybhq=true ->
FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbD k _(Ybw k 6)_ Q z t _ Cz End)).
exists buf;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
exists(Yaa kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qcs.

Module Qfl.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaXG Qa46 Qa3P Qrp QSI Qdx QM9.
Import QbmQ QbFK.
Import QY QPi QcJ QJ QaoU.
Import Qa6z.
Import alignment.
Import QbIZ Qae Qad QaSX.
Import QbM5.
Import Q9K QbP Qaw Qhp Qlm QaS QdK Qa2 Qdt.
Import Qa6A.
Import QbM6 QFQ Qe8 Qbi Qax.
Import QfK Qmd Qav Qa0 Qbjq QG.
Import Qfj QcN QaP Qag Qac Qcv.
Definition Yyk:=Ybdx(strlit "hdr").
End Qfl.

Module Qc8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qez QaU Qc1 Qcs QdD.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true /\keeps_key(strlit "bs")Ydm Yec=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qfl Qd4 QaP Qdb Qcv Qa6z QcN QfK Qfa Qac Qag Qfj QkR Qd3 Qaf.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End Qc8.

Module Qdo.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.

Import QBu Qc8 Qef Qba Qan Qab Qdb QaS.
Example initialized_block_key_frame:keeps_key(strlit "bs")Ydm YAa=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhaG {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YF<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YfvM start u YMT M Base eq_refl Visit)as(bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[|exact Low];rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qdo.

Module Qcp8.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU QbP.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QbY Qfz Qby Qct.
Lemma Ygei {F}(s t:state 64 F)buf ret:
mapped s ->Yo s buf ->w2n buf<=w2n Yy ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)sk_key=Some(ValWord buf).
Proof.
intros M H Hi E;change(evaluate(Seq Ybk7 Ybnj,s)=(Some(panSem.Return ret),t))in E.
destruct(YaB Ybk7 Ybnj s t ret eq_refl E)as(mid & A & Tail).
destruct(Yr6 s mid sk_key 64 buf(proj1 M)H Hi eq_refl A)as(_ & _ & _ & G).
rewrite(Yao _ _ sk_alloc_callees(Ybnj,mid) (proj1(YP _ _ _ _ A M))eq_refl _ _ Tail).
change(FLOOKUP(globals mid)sk_key=Some(ValWord buf));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YhLw {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(Ycgz,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)sk_key=Some(ValWord buf) /\records_in_order t base hp buf[YaC].
Proof.
intros M G Hp Al Low Room Limit Run;destruct(YcM _ _ _ _ _ _ Run)as(u & W1 & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(v & W2 & Last).
destruct(YdjM s u base 56 G W1)as(G1 & _).
destruct(YdjM u v base 64 ltac:(rewrite G1;exact G)W2)as(G2 & _).
destruct(YeXZ(strlit "bs")80[YaC]journal_tail v t base hp ret(or_intror eq_refl)eq_refl
(YP _ _ _ _ W2(YP _ _ _ _ W1 M))ltac:(rewrite G2,G1;exact G)
ltac:(unfold Yo;rewrite G2,G1;exact Hp)Al Low Room Limit Last)
as(mid & buf & (Ptr & Abuf & Bounds & Row & _) & Map & _ & Bind & Tail).
exists buf;split;[exact(Ygei mid t buf ret Map Ptr(proj2 Bounds)Tail)|].
destruct(Ygep mid t base buf ret Map Bind Ptr Abuf ltac:(lia)ltac:(lia) (proj2 Bounds)Tail)as(stop & H & A & End & Rows & Frame).
apply(YdQu mid t base hp buf[YaC]80(fun _=>True)Row Room(proj1(evaluate_invariants _ _ _ _ Tail))).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a Bound _;apply(Frame a Bound);intros r[].
Qed.
End Qcp8.

Module Qcf9.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import Qab QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.
Import Qef Qcp8 Qby Qdo.
Theorem Yfao {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base lo buf,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord buf) /\
w2n base+80<=w2n lo /\records_in_order t base lo buf[YaC].
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)
as(u & last & Path & At & _ & Whole).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Data).
pose proof(YvL _ YbUN(before_mark YGY root)
ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaL in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room & High & Al & Gl).
set(h:=Yaa base(n2w 80))in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yo mid h)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YP _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yao _ _ block_state_unchanged_by_tables(YAa,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcM _ _ _ _ _ _ Init)as(y & Store & Tail).
destruct(Ybi _ _ _ _ Store)as(_ & Gy).
destruct(YeXZ(strlit "bs")80 block_rows Ycgz y last base h ret(or_intror eq_refl)block_rows_checked
(YP _ _ _ _ Store Mm)ltac:(rewrite Gy;exact B)ltac:(unfold Yo;rewrite Gy;exact H)Al ltac:(lia)Room High Tail)as(q & lo & (PtrLo & AlLo & Bounds & _) & Mq & _ & Gq & Extra).
destruct(YhLw q last base lo ret Mq Gq PtrLo AlLo ltac:(lia)ltac:(lia) (proj2 Bounds)Extra)as(buf & Kbuf & Table).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd Keep)as G2;change(globals t=globals last)in G2.
pose proof(YP _ _ _ _ Run M)as Mt;pose proof(YP _ _ _ _ Whole Mu)as Ml.
assert(Dom:memaddrs t=memaddrs last)by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,lo,buf;split;[rewrite G2;exact Binding|split;[rewrite G2;exact Kbuf|split;[lia|]]].
apply(YdQu last t base lo buf _ 80(fun _=>True)Table ltac:(lia)Dom).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End Qcf9.

Module Qdjm.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import alignment.
Import Qik Qdl QbMO QwX QdK.
Import QabU Qlx.
Theorem YiEa {F} (s t:state 64 F)tab nodes cap ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "ncap") (n2w cap) ->
Yo s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n Yy -> (cap+1)*32<dimword 64 ->
evaluate(YdhI,s)=(Some(panSem.Return ret),t) ->
Yo t(Yaa(Yaa nodes(n2w((cap+1)*32))) (n2w((cap+1)*8))).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YbHW _ _ _ _ _ _ _ _ C Hp Fit(YcfR _ _ 32 Cap)E)
as(u & final & order & OrderExact & Lu & Mu & Cu & Ou & Room & Limit & Run & Out & Gout).
assert(Tu:Ya u(strlit "t")tab /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu & Nu & Capu).
destruct(YcM _ _ _ _ _ _ Run)as(v & Put & Tail).
destruct(YbE _ _ _(Var Local(strlit "nodes"))_ _(Ybc u _ _(n2w 40)Tu)Nu Put)as(_ & Node & Other).
destruct(Ybi _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yo v order)by(unfold Yo;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YbHW _ _ _ _ _ _ _ _ Cv Ov Limit(YcfR v cap 8 Kv)Tail)as(w & z & stop & StopExact & Lw & Mw & Cw & Hstop & OrdRoom & End & Init & Mfinal & Gfinal).
assert(W:Ya w(strlit "t")tab /\ Ya w(strlit "order")order /\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw & Ow & Kw).
destruct(Yah4 w w z _ _ _ YctU ret eq_refl(YeMY _ _ _ _ Tw Ow Kw)Init)as(-> & _ & Writes).
assert(G:globals z=globals w)by(exact(globals_check_sound _ YzT YctU eq_refl w z _ Cw Init)).
unfold Yo;rewrite <-Gout,<-Gfinal,G;rewrite <-OrderExact,<-StopExact;exact Hstop.
Qed.
End Qdjm.

Module Qdjn.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import Qgk QaX.
Import QcfJ QbMO.
Import QabU Qtc Qdjm Qlx.
Import alignment.
Definition Yea2 nodes cap:=Yaa(Yaa nodes(n2w((cap+1)*32))) (n2w((cap+1)*8)).
Definition Ydci tab len raw:=Yea2(initial_node_array tab len raw) (N.max 2(w2n raw)).
Theorem Yf92 {F} (s t:state 64 F)tab keys len stride raw cap ret:
aligned 3 keys ->code s=Yi -> Yo s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n Yy ->
Ya s(strlit "t")tab -> Ya s(strlit "key_len")len -> Ya s(strlit "stride")stride ->
Ya s(strlit "cap")raw -> Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(YdAw,s)=(Some(panSem.Return ret),t) -> Yo t(Yea2(Yaa keys(n2w(cap+1)*stride)%w)cap).
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YbnO(YbCF len stride raw)).
{ unfold YbnO,YbCF;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption || reflexivity. }
destruct(YdyV s tab _ _ _ Values s t ret eq_refl T Run)as(u & Lu & Gu & Cu & Init & KeyRun).
assert(bytes:eval u Ybtw=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[Ybtw eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(YbHW _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)
as(v & last & nodes & Exact & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End & GE).
assert(Tv:Ya v(strlit "t")tab /\ Ya v(strlit "keys")keys /\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv & Key & Kv);destruct(YcM _ _ _ _ _ _ Stores)as(z & Put & Tail).
destruct(YbE _ _ _(Var Local(strlit "keys"))_ _(Ybc v _ _(n2w 32)Tv)Key Put)as(_ & KeySlot & Old).
destruct(Ybi _ _ _ _ Put)as(Lz & Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)as Cz.
pose proof(YiEa z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as Result.
unfold Yo;rewrite <-GE,<-Exact;exact Result.
Qed.
Theorem Yh8h {F} (s t:state 64 F)tab len raw ret :
code s=Yi -> Yo s tab -> w2n tab<=w2n Yy ->
Ya s(strlit "key_len")len -> Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
Yo t(Ydci tab len raw).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbHW _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)
as(entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End & GE).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & V & T & ->).
assert(Le:Ya entry(strlit "key_len")len)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn[eval extra.OPT_MMAP]in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v)in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ T)as(v & z & Vc & Guard & ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:Yo z(Yea2(Yaa keys(n2w(N.max 2(w2n raw)+1)*table_stride len)%w) (N.max 2(w2n raw)))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(Yf92 _ _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(Yf92 before _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yo,Ydci,initial_node_array;rewrite <-GE,<-Exact;exact Result.
Qed.
End Qdjn.

Module Qdjo.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8 Qgt.
Import Qak QaB QaO QdR QbI Qdjn Qsj Qcq QBI.
Definition row_end(hp:word 64)(r:record_table):=Ydci hp(n2w(record_key_size r)) (n2w(2*record_half r)).
Definition Ycz2(rows:list record_table)(hp:word 64):=List.fold_left row_end rows hp.
Lemma YkzP {F}(s t:state 64 F)hp size half:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->(N.max 2(w2n(n2w(2*half):word 64))+1)*32<dimword 64 ->
evaluate(YaCg size half,s)=(None,t) ->Yo t(Ydci hp(n2w size) (n2w(2*half))).
Proof.
intros M Hp Lim Small Run;destruct(YcW s t(Some(strlit "t"))_ _ Run)as(p & ls & sh & ret & fin & (vs & A & Lookup & Tick) & E & Frame & Loc).
cbn[YGh extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(Yo(Yl t)(Ydci hp(n2w size)(n2w(2*half))));rewrite Frame;lazymatch type of E with evaluate(_,?en)=_=>exact(Yh8h en fin hp(n2w size)(n2w(2*half))ret(proj1 M)Hp Lim eq_refl eq_refl Small E)end.
Qed.
Theorem YgPg {F}name rows tail(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
(forall r,List.In r rows ->(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64) ->
evaluate(fold_right(YasW name)tail rows,s)=(Some(panSem.Return ret),t) ->
exists mid,mapped mid /\Yo mid(Ycz2 rows hp) /\w2n(Ycz2 rows hp)<=w2n Yy /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction rows as[|r more IH];intros s hp M Hp Lim Small E;[exists s;auto|].
change(evaluate(YasW name r(fold_right(YasW name)tail more),s)=(Some(panSem.Return ret),t))in E.
unfold YasW in E;destruct(YaB(YaCg _ _)_ s t ret eq_refl E)as(u & A & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(v & Put & Next).
pose proof(YkzP s u hp _ _ M Hp Lim(Small r(or_introl eq_refl))A)as End.
pose proof(YP _ _ _ _ A M)as Mu;destruct(Ybi _ _ _ _ Put)as(_ & G).
assert(Hi:w2n(row_end hp r)<=w2n Yy).
{ destruct(YabM s u(YaCg _ _)None(w2n hp)eq_refl M ltac:(exists hp;split;[exact Hp|lia])A(or_introl eq_refl))as(q & Q & _ & Bound).
change(Yo u(row_end hp r))in End;unfold Yo in Q,End;rewrite End in Q;injection Q as <-;exact Bound. }
apply(IH v(row_end hp r) (YP _ _ _ _ Put Mu)ltac:(unfold Yo;rewrite G;exact End)Hi(fun a H=>Small a(or_intror H))Next).
Qed.
End Qdjo.

Module Qaz.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import Qab QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.
Import Qef Qcp8 Qby Qdo.
Import Qdjo.
Definition YE(base:word 64):=Ycz2[YaC] (Ycz2 block_rows(Yaa base(n2w 80))).
Lemma YfvO r:List.In r(block_rows++[YaC]) ->
(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64.
Proof. cbn[block_rows List.app List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Theorem YdaE {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord(YE base)).
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)
as(u & last & Path & At & _ & Whole).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Data).
pose proof(YvL _ YbUN(before_mark YGY root)
ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaL in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room & High & Al & Gl).
set(h:=Yaa base(n2w 80))in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yo mid h)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YP _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yao _ _ block_state_unchanged_by_tables(YAa,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcM _ _ _ _ _ _ Init)as(y & Store & Tail).
destruct(Ybi _ _ _ _ Store)as(_ & Gy).
destruct(YgPg(strlit "bs")block_rows Ycgz y last h ret(YP _ _ _ _ Store Mm)
ltac:(unfold Yo;rewrite Gy;exact H)High(fun r In=>YfvO r(List.in_or_app _ _ _(or_introl In)))Tail)as(q & Mq & Hq & Hiq & Extra).
destruct(YcM _ _ _ _ _ _ Extra)as(v & Z1 & Rest);destruct(YcM _ _ _ _ _ _ Rest)as(w & Z2 & One).
destruct(Ybi _ _ _ _ Z1)as(_ & G1);destruct(Ybi _ _ _ _ Z2)as(_ & G2).
destruct(YgPg(strlit "bs") [YaC]journal_tail w last(Ycz2 block_rows h)ret
(YP _ _ _ _ Z2(YP _ _ _ _ Z1 Mq))ltac:(unfold Yo;rewrite G2,G1;exact Hq)Hiq
(fun r In=>YfvO r(List.in_or_app _ _ _(or_intror In)))One)as(end_ & Me & He & Hie & J).
pose proof(Ygei end_ last _ ret Me He Hie J)as Buf.
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G2';change(globals t=globals last)in G2'.
exists base;rewrite G2';exact(conj Binding Buf).
Qed.
End Qaz.

Module QcF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import Qcf9 Qaz.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
YyJ s hp tab 20 24 YzC /\w2n tab+88<=w2n(YE bs) /\
YyJ s(YE bs)tab 20 24 YzC.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E & Bound & Tight)Grow Dom Cells;split;[exact(YMd _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(YMd _ _ _ _ _ _ _ _ Tight(N.le_refl _)Dom Cells)]].
Qed.
Definition Ycw {F}(s:state 64 F)(hp:word 64):=exists bs tab,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yaj s bs 72 tab /\
w2n YF<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\bounded_empty_read s hp bs tab.
Lemma Yqm {F}(s t:state 64 F)(hp next:word 64):
Ycw s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycw t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty)Grow G Dom Mem.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Theorem YaBQ input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->
exists hp,Yo st hp /\w2n hp<=w2n Yy /\Ycw st hp.


Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(Yfan _ _ _(path_mapped _ _ _ _ M E) (YaOQ input ctxt s0 k D _ E)Run)as(owner & hp & G & OwnerLow & H & _ & Limit & Rows).
destruct(YhaG start _ _ _ M(Yad _ _ _ D)E Run)as(bs & Bs & Sb);rewrite G in Bs;injection Bs as <-.
pose proof(YaOQ input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(Yfao _ _ _ Mi Ar Run)as(bs & lo & buf & B2 & Key & Old & block & frontier & Below & (Slot & Room & Table) & Bound & _).
rewrite G in B2;injection B2 as <-.
destruct(YdaE _ _ _ Mi Ar Run)as(bs & B2 & Address);rewrite G in B2;injection B2 as <-.
rewrite Key in Address;injection Address as Eq.
destruct(Ye1x start _ _ _ M(Yad _ _ _ D)E Run)as(w & K & stop & Ptr & Floor & Fits);change(FLOOKUP(globals last)sk_key=Some(ValWord w))in K;rewrite Key in K;injection K as <-.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp;split;[exact H|split;[lia|]];exists owner,block;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]].
split;[apply(YMd _ _ _ hp _ _ _ _ Table ltac:(lia)eq_refl);reflexivity|].
rewrite <-Eq;split;[lia|apply(YMd _ _ _ buf _ _ _ _ Table Bound eq_refl);reflexivity].
Qed.

Import Qfl QaU Qbk Qez QbB.
End QcF.

Module QGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Definition YDP {F}(s:state 64 F)(hp bs tab:word 64):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yaj s bs 72 tab /\
w2n YF<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(YyJ s hp tab 20 24 YzC \/YGA s hp tab 20 24).
End QGp.

Module Q34.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY QcF Qd4 Qan.
Import QGp.
Theorem YetS {F}(s t:state 64 F)hp bs tab ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yaj s bs 72 tab ->
w2n YF<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->
YyJ s hp tab 20 24 YzC ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YDP t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(YcPc s t bs tab hp 20 24 ret M B Slot Initial Run)as(G & Live & _).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(Yoj s t bs tab ret(proj1 M)B Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
change(YyJ(Yl s)hp tab 20 24 YzC)in Initial;rewrite <-Entry in Initial.
destruct Initial as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in *;rewrite <-Cell.
change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
refine(Ya3V en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half)_ v Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Body _ _).
left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End Q34.

Module Q4Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Theorem Yju9 {F}(s t:state 64 F)bs tab hp key ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yaj s bs 72 tab ->
88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
YGA s hp tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
(forall ks ns ord cap pos next,YxL s tab ks ns ord 20 24 cap pos next ->Yoi tab hp ks ns ord cap 24 key 20) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yaj t bs 72 tab /\YGA t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(Yoj s t bs tab ret(proj1 M)Bs Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YGA(Yl s)hp tab 20 24)in Live;rewrite <-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,YxL en tab ks ns ord 20 24 cap pos next ->Yoi tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(YxL(Yl s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact R. }
destruct(YgbO en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold YkQ;lia)eq_refl Qe Me T K V Body)as(stop & Stop & As_ & Limits & Lf).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yao(strlit "bs")setter_member(proj1(YaMv _(or_intror eq_refl))) (Yh guestFn_record_pre_state_read,s) (proj1 M) (proj2(YaMv _(or_intror eq_refl)))_ _ Run);exact Bs.
- split;[|change(YGA(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in *;rewrite <-Cell;change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End);pose proof Ready as((Lay & _) & _);pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(YatJ en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v bs 80 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+ right;split;[unfold YkQ;lia|split;[exact Ready|repeat split;intros;lia]].
+ unfold Ynz,YS;repeat split;lia.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q4Y.

Module Q4r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Definition Ye0u {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,
YxL s tab ks ns ord 20 24 cap pos next ->Yoi tab hp ks ns ord cap 24 key 20.
Lemma YdIq {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->Ye0u s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout & _) & _);pose proof Layout as(_ & Gap & _).
split;[apply YbMT;lia|split;[lia|apply(YbMS s tab ks ns ord pos 20 24 cap key Layout);[apply YbMT;lia|lia]]].
Qed.
Theorem YkzM {F}(s t:state 64 F)hp bs tab key ret:
mapped s ->YDP s hp bs tab ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ya s(strlit "addr")key ->Ye0u s hp tab key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\YDP t stop bs tab.
Proof.
intros M(B & S & Low & Gap & Fit & [Empty|Live])Hp A Hi K Q Run.
- destruct(YetS s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G & L).
exists hp;split;[unfold Yo;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n YF /\ sourceBase<=w2n YF)by(vm_compute;split;discriminate).
destruct(Yju9 s t bs tab hp key ret M B S ltac:(lia)Gap ltac:(lia)Fit Live Hp A Hi K Q Run)as(stop & P & Al & Lim & Bt & St & Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold YDP;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End Q4r.

Module QjW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qh6 QkA QkP Qc1 QdD Qaf Qaw.
Import QGp QcF.
Import Qbc Qdl Qan.
Definition Yxu {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yaj s bs 72 tab /\
w2n YF<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(forall base bytes,owns base bytes ->YS base bytes bs 80) /\
(YyJ s hp tab 20 24 owns \/YHO s hp tab 20 24(Yvl owns tab 24)).
Lemma Yg3g {F}(s t:state 64 F)base bytes seg len a:
YdA s t(w2n base)bytes ->YS base bytes seg len ->
YA seg len a ->memory t a=memory s a.
Proof. intros Keep[A|B] [Low High];apply Keep;lia. Qed.
Theorem YeOb {F}(s t:state 64 F)hp bs tab owns base bytes:
Yxu s hp bs tab owns ->owns base bytes ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n base)bytes ->
Yxu t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Outside & Shape)Member G Dom End Keep.
assert(Cell:forall ptr off len,YS base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->
Yj t ptr off=Yj s ptr off).
{ intros ptr off len Away Bound Room;unfold Yj;apply(Yg3g _ _ _ _ _ _ _ Keep Away).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80(Outside _ _ Member)ltac:(lia)ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Sep & Ready & Count & Twice & Min & Ak & An & Ao & Hi)].
- left;pose proof Empty as(ks & ns & ord & half & _ & _ & _ & _ & _ & _ & _ & _ & Sep).
apply(YMd s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;apply(Cell tab off 88(proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(YaHm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YkQ;lia)Dom End).
destruct(Sep _ _ Member)as(A & Bk & C & O);intros seg len a Segment In.
apply(Yg3g _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem YjZr {F}(s t:state 64 F)hp bs tab owns buf ret:
Yxu s hp bs tab owns ->owns buf 64 ->mapped s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
Yxu t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(Yjn s t buf ret(proj1 M)G ltac:(lia)Run)as(Gl & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & End & _).
apply(YeOb s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a[A|B];apply Keep;lia.
Qed.
Lemma Ygty {F}(s:state 64 F)limit hp(owns:word 64->N->Prop):
Ycw s limit ->w2n limit<=w2n hp ->
(forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,Yxu s hp bs tab owns.
Proof.
intros(bs & tab & Bs & Slot & Low & Gap & Fit & (ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _) & _)Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_ & Nend & _) & _ & Kend & _).
unfold Ynz;repeat split;right;lia.
Qed.
End QjW.

Module Q0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Lemma YbLu {F}(s:state 64 F)hp bs tab owns:
Yxu s hp bs tab owns ->YDP s hp bs tab.
Proof.
intros(B & S & Lo & Gap & Fit & _ & Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks & ns & ord & h & Lay & Head & Zero & Min & Ak & An & Ao & End & _)|(ks & ns & ord & h & pos & next & _ & Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem YgPc {F}(s t:state 64 F)hp bs tab key ret owns:
mapped s ->Yxu s hp bs tab owns ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Ya s(strlit "addr")key ->Ye0u s hp tab key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\Yxu t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(YkzM s t hp bs tab key ret M(YbLu _ _ _ _ _ L)Hp Ah Hi Key Query Run)as(stop & Ptr & Al & Span & Bt & St & Low & Gap & Fit & _).
destruct L as(B & Slot & _ & _ & _ & Outside & Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(Yoj s t bs tab ret(proj1 M)B Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
assert(Hf:Yo fin stop)by(change(Yo(Yl t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(YHO(Yl t)stop tab 20 24(Yvl owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(YyJ(Yl s)hp tab 20 24 owns)in Empty;rewrite <-Entry in Empty.
destruct(YbZc en fin tab hp 20 24 owns key(n2w 1)v Empty Bounds He Hi Me T K V Body)as(P & R & _).
unfold Yo in P,Hf;rewrite Hf in P;injection P as <-;exact R.
- change(YHO(Yl s)hp tab 20 24(Yvl owns tab 24))in Live;rewrite <-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(Yb1z en fin tab hp key(Word(n2w 1))v 20 24 3 _ Live
ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header & _);destruct(Bounds b len H)as(_ & _ & End);split;[exact Header|split;[left;lia|split;left;lia]])
He Ah Hi Base ltac:(unfold YkQ;lia)eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(YxL(Yl s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact Ready)
Me T K V Body)as(q & P & _ & _ & R).
unfold Yo in P,Hf;rewrite Hf in P;injection P as <-;exact R.
Qed.
End Q0c.

Module QbM8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Q4r QdV.
Definition YcHK(lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem Yg21 {F}(s t:state 64 F)owner tab frontier hp key ct ce:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yaj s owner 8 tab ->
sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->
YGA s frontier tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(YdR 8 "addr",s)=(None,t) ->
exists stop,Yo t stop /\YHO t stop tab 20 24(YcHK ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(YkP s t _ _ owner tab key(proj1 M)Ts Slot K Run)as(en & fin & v & T & Key & Value & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YGA(Yl s)frontier tab 20 24)in Live;rewrite <-Entry in Live.
assert(Owned:YHO en hp tab 20 24(YcHK ct ce)).
{ destruct Live as(ks & ns & ord & half & pos & next & R & N & Twice & Min & Ak & An & Ao & End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(Yb1z en fin tab hp key(Word(n2w 1))v 20 24 3(YcHK ct ce)Owned
ltac:(intros;right;lia)He Ah Hi Base ltac:(unfold YkQ;lia)eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(YdIq en hp tab key Old ltac:(lia)ks ns ord cap pos next Ready))
Me T Key Value Body)as(stop & H & Al & Bounds & Out).
exists stop;split;[change(Yo(Yl t)stop)|change(YHO(Yl t)stop tab 20 24(YcHK ct ce))];rewrite Exit;assumption.
Qed.
End QbM8.

Module Q5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qh6 QkA QkP Qc1 QdD Qaf Qaw.
Import QGp QcF.
Import QbM8.
Lemma YgxW {F}(s t:state 64 F)tab hp P:
YHO s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YHO t hp tab 20 24 P.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(YaHm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold YkQ;lia)Dom Byte).
intros seg bytes a Member(Start & Last);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF & NE & _) & KF & KE & _);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Q5b.

Module Qaat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Definition YfvF(low high b:word 64)(bytes:N):=88<=w2n b /\24<=bytes /\w2n low<=w2n b /\w2n b+bytes<=w2n high.




Lemma YbUL {F}(s t:state 64 F)hp bs tab owns:
Yxu s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yxu t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Sep & Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YMd s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YgxW s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qaat.

Module Qa4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qco Qds QcD QaO Qe2 Qc9 QaI.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition YcT a:=2*array_half a.
Definition YJE tab stride a:=Ytq tab(array_keys a)(array_nodes a)(array_order a)(YcT a)stride.
Definition Y2r {F}(s:state 64 F)(hp tab:word 64)size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcT a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
((YdP s tab ks ns ord(n2w 0)size stride cap /\Ydj s tab(n2w 0)(n2w 1)cap stride /\Yd5 s tab) \/
exists pos next,YxL s tab ks ns ord size stride cap pos next /\0<w2n next<=cap /\w2n next=2*w2n pos).
Lemma YgU {F}(s:state 64 F)hp tab size stride a:
Y2r s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,YJE tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Low Str.
assert(L:exists pos,YdP s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(YcT a)).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcT in *;repeat split;nia.
Qed.
Lemma Yfr {F}(s t:state 64 F)hp stop tab size stride lanes a:
Y2r s hp tab size stride a ->w2n hp<=w2n stop ->YkQ size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,YJE tab stride a b n ->YA b n cell ->memory t cell=memory s cell) ->
Y2r t stop tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Grow Width Lanes Dom Byte Same.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]].
destruct Shape as[(Layout & Head & Empty)|(p & q & Ready & Range & Twice)].
- left;pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall i,i<=80 ->Yj t tab i=Yj s tab i).
{ intros i B;unfold Yj;apply(Same tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt(array_nodes a));lia);lia. }
assert(Slot:forall i v,i<=80 ->Yaj s tab i v ->Yaj t tab i v).
{ intros i v B[D V];split;[now rewrite Dom|now rewrite Cell]. }
split.
+ pose proof(proj1 Layout)as R;unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold Yd5;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(YaHm s t tab _ _ _ size stride lanes _ p q Ready(proj2 Range)Ak Lanes Width Dom Byte Same)|auto].
Qed.
End Qa4.

Module Qra.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.
Import QMs Qbyx Qr4 Qvx QgP.
Definition Yri(slots:list(word 64)):=hd(n2w 0)slots.
Fixpoint pool_links {F}(s:state 64 F)nodes(slots:list(word 64)):Prop:=
match slots with[]=>True |i::rest=>Yfa s nodes i 0(Yri rest) /\pool_links s nodes rest end.
Definition YuG {F}(s:state 64 F)tab nodes(frontier:word 64) (live:word 64->Prop)slots:=
Yaj s tab 72(Yri slots) /\NoDup slots /\
Forall(fun i:word 64=>0<w2n i<w2n frontier /\~live i)slots /\pool_links s nodes slots.
Definition YsZ(count frontier:word 64)(slots:list(word 64)):=
w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma YakF {F}(s t:state 64 F)nodes slots:
pool_links s nodes slots ->(forall i,List.In i slots ->memory t(YbJ nodes i(n2w 0))=memory s(YbJ nodes i(n2w 0))) ->
pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head & Tail);split;[unfold Yfa in *;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem YgD4 {F}(s t:state 64 F)tab nodes frontier live i rest cap ret:
YuG s tab nodes frontier live(i::rest) ->YuJ tab nodes cap ->w2n frontier<=cap+1 ->
Yaj s tab 40 nodes ->memaddrs s(YbJ nodes i(n2w 0)) ->code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\ ~List.In i rest /\ ~live i /\
YuG t tab nodes frontier live rest /\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] & Dist & All & Link & Tail)Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead]Other];subst.
assert(NZ:i<>n2w 0)by(intro E;subst i;change(0<0<w2n frontier)in Inside;lia).
destruct(YbB6 s t tab i ret T D H NZ Run)as(-> & Frame).
destruct(Ycfv s t tab nodes i(Yri rest)_ Code Ns(conj Link Access)T D H NZ Run)as(G & Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(YakF s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(Yyl tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E.
Qed.
End Qra.

Module QPK.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.
Import QMs Qbyx Qr4 Qvx QgP.
Import Qra QPp.
Lemma YgDV(m:word 64->word_lab 64)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes(m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=
match slots with[]=>true |i::rest=>
(0<?w2n i) && (w2n i<?w2n frontier) && negb(live i) &&
negb(existsb(fun j=>bool_decide(i=j))rest) &&
bool_decide(theWord(m(YbJ nodes i(n2w 0)))=Yri rest) &&
check_pool_nodes m nodes frontier live rest end.
Lemma Yhs9(i:word 64)rest:
negb(existsb(fun j=>bool_decide(i=j))rest)=true <->~List.In i rest.
Proof.
rewrite Bool.negb_true_iff;split.
- intros No In;assert(Yes:existsb(fun j=>bool_decide(i=j))rest=true)
by(apply existsb_exists;exists i;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
- intros Not;destruct(existsb _ rest)eqn:E;[|reflexivity];apply existsb_exists in E as(j & J & Eq).
apply bool_decide_spec in Eq;subst j;contradiction.
Qed.
Theorem YhZe {F}(s:state 64 F)nodes frontier live slots:
check_pool_nodes(memory s)nodes frontier live slots=true <->
NoDup slots /\Forall(fun i:word 64=>0<w2n i<w2n frontier /\~(live i=true))slots /\pool_links s nodes slots.
Proof.
induction slots as[|i rest IH];cbn[check_pool_nodes pool_links].
- split;[intros;split;[constructor|split;constructor]|reflexivity].
- rewrite !Bool.andb_true_iff,Yhs9,!N.ltb_lt,Bool.negb_true_iff,IH.
split.
+ intros(Ch & Uni & Safe & Links);destruct Ch as[[[[L U]Dead]Fresh]Link].
apply bool_decide_spec in Link;split;[now constructor|split;[constructor;[split;[lia|congruence]|exact Safe]|]].
split;[unfold Yfa;rewrite <-(Link);apply YgDV|exact Links].
+ intros(Uni & Safe & Lk & More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U]Dead]Valid];subst.
assert(B:live i=false)by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(YbJ nodes i(n2w 0)))=Yri rest)=true)
by(apply bool_decide_spec;unfold Yfa in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition Yehb(m:word 64->word_lab 64)(tab nodes count frontier:word 64)live slots:=
bool_decide(theWord(m(tab+n2w 72)%w)=Yri slots) &&
(w2n frontier =? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&
check_pool_nodes m nodes frontier live slots.
Theorem YkBr {F}(s:state 64 F)tab nodes count frontier live slots:
memaddrs s(tab+n2w 72)%w ->
(Yehb(memory s)tab nodes count frontier live slots=true <->
YuG s tab nodes frontier(fun i=>live i=true)slots /\YsZ count frontier slots).
Proof.
intro D;unfold Yehb;rewrite !Bool.andb_true_iff,N.eqb_eq,YhZe.
split.
- intros(Pair & Unique & Ok & Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold Yj;rewrite <-Head;apply YgDV]|auto]|exact Bal].
- intros(([Domain H] & Unique & Ok & Links) & Bal);split;[split;[apply bool_decide_spec;unfold Yj in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End QPK.

Module Qe0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qco QaO Qe2 QaI.
Import Qa4 QBA QHy Qra QPK QfJ Qds QcD QkU Qc9.
Definition YWK {F}(s:state 64 F)(hp tab:word 64)size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcT a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
exists pos next live slots,YdP s tab ks ns ord pos size stride cap /\Ydj s tab(Yri slots)next cap stride /\
YuG s tab ns next live slots /\YsZ pos next slots /\0<w2n next<=cap /\
(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0 /\Yd5 s tab /\forall i,~live i) \/(0<w2n pos /\exists root tag,YyW s tab ns ord root size pos cap live tag(fun i=>QkU.slot_address ks i stride))).
Lemma YbHf {F}(s:state 64 F)tab ns next cap stride live:
Ydj s tab(n2w 0)next cap stride ->YuG s tab ns next live[].
Proof.
intros H;split;[exact(H 72 _(or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem YJM {F}(s:state 64 F)hp tab size stride a:
Y2r s hp tab size stride a ->YWK s hp tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout & Head & Empty)|(pos & next & ((Layout & Head) & root & live & tag & Idx & Bound) & Range & Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YbHf;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YbHf;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold YsZ;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma YcDj {F}(s:state 64 F)hp tab size stride a:
Y2r s hp tab size stride a ->Yj s tab 72=panSem.Word(n2w 0).
Proof.
intros(_ & _ & _ & _ & _ & [(L & Head & _)|(p & q & ((_ & Head) & _) & _)]);
exact(proj2(Head 72 _(or_introl eq_refl))).
Qed.
Lemma YkFZ {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:
leaf<>n2w 0 ->YuG s tab ns next live(leaf::slots) ->~Y2r s hp tab size stride a.
Proof.
intros Nz((D & H) & _)Fresh;pose proof(YcDj s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End Qe0.

Module QP0.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.
Import QMs Qbyx Qr4 Qvx QgP.
Import Qra QPp.
Theorem YgSp {F}(s t:state 64 F)tab nodes root bytes cap next slots:
YuG s tab nodes next(fun i=>i=root)slots ->YsZ(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap+1 ->YuJ tab nodes cap ->
code s=Yi ->Ya s(strlit "t")tab ->Yaj s tab 0 bytes ->
Yaj s tab 40 nodes ->Yaj s tab 56 root ->Yaj s tab 24(n2w 1) ->
Yqv s nodes(bytes*n2w 8)%w(fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->
Yfa s nodes root 16(n2w 0) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yaj t tab 24(n2w 0) /\Yaj t tab 56(n2w 0) /\
YuG t tab nodes next(fun _=>False)(root::slots) /\YsZ(n2w 0)next(root::slots).
Proof.
intros(Free & Unique & All & Links)Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(YeT2 s t tab nodes root bytes(Yri slots)cap C T Sep ltac:(lia)Len Nodes Root Count Free Tree Back Run)
as(Zero & Empty & Head & Link & Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+ constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+ split.
* constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
* split;[exact Link|apply(YakF s t nodes slots Links)].
intros j J;destruct(All j J)as(R & Diff);apply Frame.
1:exact(fun E=>Yyl tab nodes cap j(n2w 0)24 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yyl tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yyl tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
destruct Sep as(_ & Safe & _);rewrite(YqO nodes j(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity)),(YqO nodes root(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity))in E;lia.
- unfold YsZ in *;change(w2n next=2+N.of_nat(length slots))in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End QP0.

Module Qhy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qco Qds QcD QaO Qe2 Qc9 QaI.
Import Qa4.
Definition Ycar(owns:word 64->N->Prop)tab stride a:=
Yvl owns tab stride(array_keys a)(array_nodes a)(array_order a)(YcT a).
Lemma Yd3C {F}(s:state 64 F)hp tab size stride owns:
YHO s hp tab size stride(Yvl owns tab stride) ->
exists a,Y2r s hp tab size stride a /\Ycar owns tab stride a.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Twice & Min & Ak & An & Ao & End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem YeBk {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
Y2r s hp tab size stride a ->Ycar owns tab stride a ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct key size cell ->exists b n,owns b n /\YA b n cell) ->
w2n key+size<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n tab ->
YkQ size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Y2r t stop tab size stride new /\Ycar owns tab stride new /\
forall b n cell,owns b n ->YA b n cell ->memory t cell=memory s cell.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay & Head & Empty)|(p & q & Ready & Range & Twice)].
- assert(E:YyJ s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(YbZc s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht & R & Frame).
destruct(Yd3C _ _ _ _ _ _ R)as(new & Post & S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:YHO s hp tab size stride(Yvl owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(YcpJ s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)
as((stop & P & Al & Span & R) & Frame).
destruct(Yd3C _ _ _ _ _ _ R)as(new & Post & S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End Qhy.

Module Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qco Qds QcD QaO Qe2 Qc9 QaI.
Import Qa4.
Import Qhy.
Record table_instance:={Yv:word 64;Yas:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition YV r:=YJE(Yv r)(table_stride r)(table_arrays_at r).
Definition Yay {F}(s:state 64 F)hp r:=
sourceBase<=w2n(Yv r) /\YkQ(Yas r) /\8<=table_stride r /\
Y2r s hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r).
Definition Yat(F:word 64->N->Prop)r:=forall b n c k,F b n ->YV r c k ->YS b n c k.
Lemma YeZ owns r:Yat owns r <->Ycar owns(Yv r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold Ynz;repeat split;apply(A b n _ _ Own);unfold YV,YJE,Ytq;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head & Keys & Nodes & Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma YCx r q:Yat(YV r)q ->Yat(YV q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold YS;auto. Qed.
Definition YdC {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:=
(forall r,List.In r rows ->Yay s hp r /\Yat owns r) /\
forall r q,List.In r rows ->List.In q rows ->Yv r<>Yv q ->Yat(YV q)r.
Definition Ymx(owns:word 64->N->Prop)rows(b:word 64)(n:N):Prop:=
owns b n \/exists r,List.In r rows /\YV r b n.
Definition Ydt r a:=Build_table_instance(Yv r)(Yas r)(table_lanes r)a.
Theorem Ybga {F}(s t:state 64 F)hp owns r rows key value ret:
YdC s hp owns(r::rows) ->(forall q,List.In q rows ->Yv r<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct key(Yas r)cell ->exists b n,Ymx owns rows b n /\YA b n cell) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YdC t stop owns(Ydt r new::rows) /\
forall b n a,Ymx owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros(Items & Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base & Width & Wide & Rep) & Sep).
assert(Full:Yat(Ymx owns rows)r).
{ intros b n c k[O|(q & In & S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ymx owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(YgU _ _ _ _ _ _ R B Str b n Seg). }
destruct(YeBk s t hp(Yv r)(Yas r)(table_stride r)(table_lanes r)(table_arrays_at r)(Ymx owns rows)key value ret
Rep(proj1(YeZ _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop & a & P & Al & Span & New & S & Frame).
set(fresh:=Ydt r a).
assert(Apart:Yat(Ymx owns rows)fresh)by(apply(proj2(YeZ _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q[<-|In].
+ split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yfr s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qar.

Module QQz.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Theorem YlcE {F}(s t:state 64 F)hp tab a size stride root next slots:
let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=YcT a in
1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
YdP s tab keys nodes order(n2w 1)size stride cap ->
Ydj s tab(Yri slots)next cap stride ->
YuG s tab nodes next(fun i=>i=root)slots ->YsZ(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap ->Yaj s tab 56 root ->
Yqv s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->
Yfa s nodes root 16(n2w 0) ->code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YWK t hp tab size stride a /\
Yehb(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true /\
~Y2r t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End(R & KL & KR & _ & Width & Len & Str & Keys & Ns & Count & Ord)
H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:YuJ tab nodes cap)by(destruct R as(Lo & NR & OR);pose proof(w2n_lt order);unfold YuJ;split;[lia|split;[lia|auto]]).
destruct(YgSp s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia)Sep Code T Len Ns Root Count Tree Back Run)
as(Zero & Empty & New & Balanced).
destruct(YeT2 s t tab nodes root(n2w size)(Yri slots)cap Code T Sep ltac:(lia)Len Ns Root Count(proj1 Pool)Tree Back Run)
as(_ & _ & Free & _ & Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w Low D24 D56 D72[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold Yj;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply Ydg in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity].
exact(Yyl tab nodes cap root(n2w 0)off Sep ltac:(lia)ltac:(reflexivity)Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+ change(YdP t tab keys nodes order(n2w 0)size stride cap).
unfold YdP;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+ split.
* intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
* split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+ apply(proj2(YkBr t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head & Unique & All & Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i[Bounds _];split;[exact Bounds|discriminate].
+ eapply YkFZ;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64))with 0 in Range;lia.
Qed.
End QQz.

Module QaW.
Import Base.
Import panSem.
Import QJ QfO.
Open Scope N_scope.
Lemma YaN {F} root(start:state 64 F)body entry:
reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply YDd;assumption]]. Qed.
End QaW.

Module QfH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QdB QaB QPi Qb0 Qc2 QaM Qam QcN Qa8 QT Qaa QJ QN QY Q4S QU.
Open Scope N_scope.
Local Opaque Yi.
Definition constructor_tail:=match find_binding(strlit "hdr")attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QfH.

Module Qey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition YUQ f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(YaE YHq YUQ)(functions guestAst)=true /\excludes_site YHq YUQ YfU=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qey.

Module QfM.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad Qae QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QaP QY QaJ Qa89 Qa8.
Definition YM7:=Seq(Yf2T 104 88)(Seq(Yf2T 112 96)copy_tail).
Definition Ycxt(p:prog 64):=forall F(s t:state 64 F)hdr ret,
mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached p s YM7 pre /\evaluate(YM7,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hdr /\FLOOKUP(locals pre)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\forall a,w2n a<w2n hdr ->memory pre a=memory s a.
Lemma Yh9P:Ycxt YM7.
Proof. intros F s t h ret M H B E;exists s,t;split;[apply reached_root|];auto. Qed.
Lemma Yh9Q addr val off q:YyK(strlit "h")addr=Some off ->off<248 ->Ycxt q ->
Ycxt(Seq(Store addr val)q).
Proof.
intros Offset Small Tail F s t h r M H B E.
destruct(YcM _ _ _ _ _ _ E)as(u & S & R).
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ S));exact H).
destruct(Tail F u t h r(YP _ _ _ _ S M)Hu B R)as(pre & last & At & Run & Hp & Pl & Kept).
exists pre,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|].
split;[exact Run|];split;[exact Hp|];split;[rewrite Pl,(proj1(Ybi _ _ _ _ S));reflexivity|];intros a Lo;rewrite Kept by exact Lo.
exact(proj1(record_store _ 248 addr val off Offset Small F s u None h a M H B Lo S)).
Qed.
Lemma Yh9O k sh args q:k<>strlit "h" ->k<>strlit "pl" ->Ycxt q ->
Ycxt(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne Npl Tail F s t h r M H B E.
destruct(YAU _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & pc & ls & rt & v & z & end_ & Args & L & _ & Call & Cont & Run).
rewrite(proj1 M)in L;pose proof(Ya16 _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Run with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Hb:Ya bound(strlit "h")h)by(apply Yav;[exact Ne|exact H]).
destruct(Tail F bound end_ h r(YP _ _ _ _ Call M)Hb B Run)as(pre & last & At & Pay & Hp & Pl & Keep).
exists pre,last;split;[eapply Yn;eassumption|];split;[exact Pay|];split;[exact Hp|];split.
- rewrite Pl;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a Lo;rewrite Keep by exact Lo;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Definition Ycfa:=match byte_tail with Seq _ q=>q|_=>panLang.Skip end.
Theorem Yhzr:Ycxt Ycfa.
Proof.
unfold Ycfa,byte_tail,marked_tail;cbn[prefix_target Ychb YfU Yh guestFn_payload_header body].
repeat first[exact Yh9P|eapply Yh9Q;[reflexivity|vm_compute;reflexivity|]|apply Yh9O;[discriminate|discriminate|]].
Qed.
End QfM.

Module QbmR.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad Qae QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QY QaJ Qa89 Qa8.
Import Qc2 QfM Q3z Qbc Qa0 QbY QPi.
Import Qne QcN QaP.
Definition Ybsp:=match YfU with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Definition YbHR:=match Ybsp with Seq _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.




Definition Ydy3(p:prog 64):=forall F(s t:state 64 F)hdr a,mapped s ->Ya s(strlit "h")hdr ->
w2n hdr+248<=dimword 64 ->w2n a+8<=w2n hdr ->evaluate(p,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\memory t a=memory s a.
Lemma Yf6j:Ydy3(YEx(loc "h")(panLang.Const(n2w 248))).
Proof.
intros F s t hdr a M H B Lo E.
destruct(YNX s t(loc "h")(panLang.Const(n2w 248))hdr 248(proj1 M)H eq_refl eq_refl B E)as(L & G & Mem).
exact(conj L(conj G(Mem a(or_introl Lo)))).
Qed.
Lemma YdyU addr val off:YyK(strlit "h")addr=Some off ->off<248 ->Ydy3(Store addr val).
Proof.
intros Offset Small F s t hdr a M H B Lo E;destruct(record_store _ 248 addr val off Offset Small F s t None hdr a M H B ltac:(lia)E)as(Mem & G).
exact(conj(proj1(Ybi _ _ _ _ E))(conj G Mem)).
Qed.
End QbmR.

Module QaSm.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad Qae QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QaP QY QaJ Qa89 Qa8.
Import Qc2 QfM Q3z Qbc Qa0 QbY QPi.
Definition YgtG:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq YgtG Ycfa.
Proof. reflexivity. Qed.
End QaSm.

Module Qbk3.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ.
Import QyO Qah.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QaP QY QaJ Qa89 Qa8.
Import QbY Qa0 Qi1 Qae QawG Qaj Qa0P Qat QaX.
Lemma YaQF {F}(start s t:state 64 F)root key tail n hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->
reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail)s ->
evaluate(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
globals b=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w n))) /\
w2n hp+n<=w2n(Yaa hp(n2w n)) /\w2n(Yaa hp(n2w n))<=w2n Yy /\
evaluate(tail,b)=(Some(panSem.Return ret),fin).
Proof.
intros M Ptr Bound Small Path Run;destruct(YAU _ _ _ _ _ _ _ _ _ _ Path Run)
as(vs & pc & ls & rt & val & z & fin & Args & Look & _ & Call & Cont & Body).
injection Args as <-. unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w n)val(proj1 M)eq_refl Call)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
specialize(Room Bound);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end.
split;[exact Cont|];split;[exact(YP _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|].
split;[exact Gl|];auto.
Qed.
End Qbk3.

Module Qb8j.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad Qae QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QY QaJ Qa89 Qa8.
Import Qc2 QfM Q3z Qbc Qa0 QbY QPi.
Import Qne QcN QaP.

Import QbmR.
Definition YdhB(p:prog 64):=forall F(s t:state 64 F)ret hdr,
mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s YbHR u /\mapped u /\locals u=locals s /\globals u=globals s /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\evaluate(YbHR,u)=(Some(panSem.Return ret),last).
Lemma YjQQ:YdhB YbHR.
Proof. intros F s t ret hdr M H Lo Fit E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YjQR x q:falls_through x=true ->Ydy3 x ->YdhB q ->YdhB(Seq x q).
Proof.
intros Fall Frame Tail F s t ret hdr M H Lo Fit E;destruct(YaB x q s t ret Fall E)as(v & X & R).
destruct(Frame F s v hdr(n2w 0)M H Fit ltac:(exact Lo)X)as(L & G & _).
assert(Hv:Ya v(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F v t ret hdr(YP _ _ _ _ X M)Hv Lo Fit R)as(u & last & At & Mu & Lu & Gu & Keep & End).
exists u,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,X]|exact At]|].
split;[exact Mu|split;[congruence|split;[congruence|split;[|exact End]]]].
intros a Below;rewrite Keep by exact Below;exact(proj2(proj2(Frame F s v hdr a M H Fit Below X))).
Qed.
Theorem Yfpk:YdhB Ybsp.
Proof.
unfold Ybsp;cbn[YfU Yh guestFn_payload_header body].
repeat first[exact YjQQ|apply YjQR;[reflexivity|first[exact Yf6j|eapply YdyU;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End Qb8j.

Module QaF3.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad Qae QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QaP QY QaJ Qa89 Qa8.
Import Qc2 QfM Q3z Qbc Qa0 QbY QPi.
Import QaSm.
Theorem Yf52 {F}(s t:state 64 F)ret hdr tmp oh st pad frontier:
mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->
YbY s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->evaluate(Seq YauM byte_tail,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached(Seq YauM byte_tail)s YM7 pre /\evaluate(YM7,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hdr /\forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H Tmp Out(St & Pad & As & Ap & Bst & Bp)Fit Bt Bo Of E.
destruct(Y9I _ _ _ _ _ _ E)as(b & Byte & More).
destruct(YDQ(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB & GlB & ByteMem).
rewrite ommers_hash_site in More;destruct(YaB YgtG Ycfa b t ret eq_refl More)as(c & Hash & Tail).
pose proof(YP _ _ _ _ Byte M)as Mb;pose proof(YP _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(Yhv _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
destruct(Yhzr F c t hdr ret Mc Hc Fit Tail)as(pre & last & At & Run & Hp & Pl & Mem).
exists pre,last;split.
- eapply Yn;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite <-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Run|split;[exact Hp|]];intros a Low Below;rewrite Mem by lia.
rewrite(Ybts b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)
ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QaF3.

Module QbqO.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QaP QY QaJ Qa89 Qa8.
Import Qc2 QfM Q3z Qbc Qa0 QbY QPi.
Import QbmR QaSm Qbk3 QcJ Qad Qae QaS.
Definition Yi1I:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]Ybsp.
Definition YcSH:=Dec(strlit "raw")One(YkL(strlit "pl")0)Yi1I.
Definition YcSJ:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq YauM byte_tail).
End QbqO.

Module QgE.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QaP QY QaJ Qa89 Qa8.
Import Qc2 QfM Q3z Qbc Qa0 QbY QPi.
Import QbmR QaSm Qbk3 QcJ Qad Qae QaS.
Import Qb8j QaF3 QbqO QcF Qan Qba Qc8 Qah Qab.

Example header_keeps_block_key:keeps_key(strlit "bs")Ydm YfU=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yj6V {F}(s t:state 64 F)ret hp st pad:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ycw s hp ->
YbY s st pad YF ->evaluate(YfU,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached YfU s YM7 pre /\evaluate(YM7,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hp /\Ycw pre hp.
Proof.
intros M Hp Upper Table(St & Pad & Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs & tab & _ & _ & _ & _ & Bound & _);lia).
change(evaluate(Dec(strlit "pl")One(YkL(strlit "si")0)YcSH,s)=(Some(panSem.Return ret),t))in Run.
destruct(YES _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v & t1 & Read & _ & R1 & E1).
destruct(YES _ _ _ _ _ _ _ _ _ R1 E1)as(raw & t2 & _ & _ & R2 & E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YaQF s entry t2 _(strlit "h")Ybsp 248 hp ret M Hp Upper eq_refl R2 E2)
as(b & lastb & Rb & Mb & Lb & Memb & Gb & First & Cap1 & Eb).
set(oh:=Yaa hp(n2w 248))in *.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(Yfpk F b lastb ret hp Mb Hb Lo Fit Eb)as(c & lastc & Rc & Mc & Lc & Gc & Memc & Ec).
assert(Hc:Yo c oh)by(unfold Yo;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcSJ,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YaQF b c lastc _(strlit "oh")YcSJ 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)
as(d & lastd & Rd & Md & Ld & Memd & Gd & Second & Cap2 & Ed).
set(tmp:=Yaa oh(n2w 32))in *.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YaQF b d lastd _(strlit "tmp") (Seq YauM byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)
as(e & laste & Re & Me & Le & Meme & Ge & Third & Cap3 & Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:YbY e st pad YF)by(unfold YbY;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(Yf52 e laste ret hp tmp oh st pad YF Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre & last & At & Pay & H & Mem).
assert(Visit:reached YfU s YM7 pre)by(eapply Yn;[exact Rb|];eapply Yn;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
apply(Yqm s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity.
Qed.
End QgE.

Module QfQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QdB QnH.
Definition YfHe(p:prog 64):=match p with Seq(panLang.Store a _)_=>bool_decide(YyK(strlit "h")a=Some 104)|_=>false end.
Example payload_floor_checks:
forallb(YaE YfHe writer_family)(functions guestAst)=true /\
YjK[]YfU=true /\YhO YfU=true /\
excludes_site YlV Yl9 YfU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcSC {F}(s pre:state 64 F)low:
code s=Yi ->YaG low(globals s) ->reached YfU s YM7 pre ->
YaG low(globals pre).
Proof.
intros C Floor At;destruct payload_floor_checks as(T & Marks & Pure & No);destruct permanent_sponge_checks as(Closed & _).
refine(Ym0 YfU s low C _ YfHe T Marks Pure Floor _ pre At eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
Qed.
End QfQ.

Module Qgy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QdB.
Definition Ycoz(p:prog 64):=match p with
|Dec x One _(Dec y One _(DecCall h One f _ _)) =>
bool_decide(x=strlit "pl" /\y=strlit "raw" /\h=strlit "h" /\f=strlit "alloc")
|_=>false end.
Example early_header_exclusion:forallb(YaE Ycoz YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YecI {F} a b(s u:state 64 F):code s=Yi ->excludes_site Ycoz YIr a=true ->
reached(Seq a b)s YfU u ->exists t,evaluate(a,s)=(None,t) /\reached b t YfU u.
Proof.
intros C Clean Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaT _ _ early_header_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem Yb56 {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached QG.entry_call s YfU u ->YbY u Yc3 Yc2 YF.
Proof.
intros M Base Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x YfU u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YecI Yf2 _ entry u C eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YecI Ymg _ a u Ca eq_refl T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YecI YmB _ b u Cb eq_refl T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qgy.

Module QbI0.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO.
Import QdB QJ QagT QaM QQ Qaa Qak QaP QY Qa89 Qa8.
Import QfM Q3z Qbc Qa0 QbY QPi.
Import QaSm Qbk3 QcJ Qad Qae QaS.
Import Qb8j QaF3 QbqO QcF Qan Qba Qc8 Qah Qab.


Import Qne QaJ QnH Qc2 QbmR Qbd.
Fixpoint Ycq5(p:prog 64):prog 64:=match p with
|Seq _ q|Dec _ _ _ q=>Ycq5 q
|DecCall _ _ f _ q=>if bool_decide(f=strlit "block_rlp_length")then p else Ycq5 q
|_=>panLang.Skip end.
Definition Ybfv:=Eval cbn[Ycq5 YM7]in Ycq5 YM7.
Definition Ybfw p:=forall F(s t:state 64 F)ret hdr,
mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaG(w2n hdr)(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s Ybfv u /\evaluate(Ybfv,u)=(Some(panSem.Return ret),last) /\
Ya u(strlit "h")hdr /\YaG(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma Yi19:Ybfw Ybfv.
Proof. intros F s t ret hdr M H Fit Floor E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma Yi2b a v q off:YyK(strlit "h")a=Some off ->off<248 ->Ybfw q ->Ybfw(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t ret hdr M H Fit Floor E.
destruct(YaB(panLang.Store a v)q s t ret eq_refl E)as(z & W & Run).
destruct(Ybi _ _ _ _ W)as(L & G).
destruct(More F z t ret hdr(YP _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run)as(u & last & At & End & Hu & Credit & Keep).
exists u,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YdyU a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma Yi18 k sh e q:k<>strlit "h" ->Ybfw q ->Ybfw(Dec k sh e q).
Proof.
intros Ne More F s t ret hdr M H Fit Floor E.
destruct(YES _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v & last & _ & _ & At & Run).
destruct(More F(set_var k v s)last ret hdr M(Yav s k v _ hdr Ne H)Fit Floor Run)as(z & fin & Site & End & Hz & Credit & Keep).
exists z,fin;split;[eapply Yn;[exact At|exact Site]|auto 8].
Qed.
Lemma Yi17 k n q:k<>strlit "h" ->n<dimword 64 ->Ybfw q ->
Ybfw(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp & Hp & Low & Hi)E.
destruct(YaQF s s t _ k q n hp ret M Hp Hi Small(reached_root _ _)E)
as(b & last & At & Mb & L & Mem & G & Space & Lim & Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaG(w2n hdr)(globals b))by(exists(Yaa hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b last ret hdr Mb Hb Fit Credit Run)as(z & fin & Site & End & Hz & Cz & Keep).
exists z,fin;split;[eapply Yn;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma Yi2c name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->Ybfw q ->
Ybfw(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YEx(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp & Hp & Low & Hi)E.
destruct(YaQF s s t _(strlit name)_ n hp ret M Hp Hi ltac:(lia) (reached_root _ _)E)
as(b & last & At & Mb & L & Mem & G & Space & Lim & Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YaB(YEx(loc name)(panLang.Const(n2w n)))q b last ret eq_refl Run)as(z & Clear & Tail).
destruct(YNX b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yaa hp(n2w n)));lia)Clear)as(Lz & Gz & Same).
assert(Credit:YaG(w2n hdr)(globals z))by(exists(Yaa hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z last ret hdr(YP _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail)as(u & fin & Site & End & Hz & Cz & Keep).
exists u,fin;split;[eapply Yn;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem Ygpp:Ybfw YM7.
Proof.
unfold YM7,QdB.copy_tail;cbn[marked_tail prefix_target YfU Yh guestFn_payload_header body].
repeat first[exact Yi19|eapply Yi2b;[reflexivity|vm_compute;reflexivity|]|apply Yi18;[discriminate|]|
apply Yi2c;[discriminate|vm_compute;reflexivity|]|apply Yi17;[discriminate|vm_compute;reflexivity|]].
Qed.
End QbI0.

Module Qcga.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import Qb0 QcN QbIX.
Import QMr Q2I QcJ QaUl.
Lemma Yf6g {F}(s z:state 64 F)src size vs pc ls sh val p:
mapped s ->Ya s(strlit "p")p ->w2n p+128<dimword 64 ->
(forall v,eval s size=Some v ->exists w,v=ValWord w) ->
OPT_MMAP(eval s)[loc "p";src;size]=Some vs ->
lookup_code(code s)(strlit "rlp_encode_bytes")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists k,1<=k /\w2n p+k<=YabJ p /\val=ValWord(n2w k) /\globals z=globals s /\
forall a,w2n a+8<=w2n p ->memory z a=memory s a.
Proof.
intros M P Room Word Args Look Run;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
destruct(Word v V)as(n & ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbWu entry z _ n val M D N Room Run)as(k & Lo & Hi & Val & G & W).
exists k;split;[exact Lo|split;[exact Hi|split;[exact Val|split;[exact G|intros a Low;apply W;left;exact Low]]]].
Qed.
Definition Yi1P src size:=YLT(strlit "rlp_encode_bytes")[loc "p";src;size].
Lemma Yi1Q {F} src size cap:
(forall(s:state 64 F)v,eval s size=Some v ->exists w,v=ValWord w) ->
heapEnd+31<=cap ->cap+128<dimword 64 ->
@YNK F(Seq(Yi1P src size)cursor_advance)cap(cap+9).
Proof.
intros Word Limit Fit s t base top p M P Pos Hp Floor E.
destruct(Ya3 _ _ _ _ E)as(u & B & A).
destruct(YapK _ _ _ _ B)as(vs & pc & ls & sh & val & z & Args & L & Run & ->).
destruct(Yf6g s z src size vs pc ls sh val p M P ltac:(lia) (Word s)Args L Run)as(k & Lo & End & -> & G & W).
destruct(YaS8 s z t p k P A)as(Q & Gt & Mt);unfold YabJ in End.
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[congruence|intros a Low;rewrite Mt;apply W;lia]]].
Qed.
Lemma Yi2C {F} e cap:cap+56<dimword 64 ->
@YNK F(Seq(YLT(strlit "rlp_put_u256")[loc "p";e])cursor_advance)cap(cap+33).
Proof.
intros Fit s t base top p M P Pos Hp Range E.
apply(YbCc e cap Fit s t base top p M P Pos Hp Range).
destruct(Ya3 _ _ _ _ E)as(u & Call & Step);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
assert(Equal:evaluate(YaDe e,s)=evaluate(YLT(strlit "rlp_put_u256")[loc "p";e],s)).
{ unfold YaDe,YLT;rewrite(evaluate_eqn(panLang.Call _(strlit "tx_put_u256")_)),(evaluate_eqn(panLang.Call _(strlit "rlp_put_u256")_));cbn[evaluate_body].
rewrite(proj1 M);destruct(OPT_MMAP _ _)as[vs|];[|reflexivity];cbn[option.OPTION_BIND];unfold lookup_code.
assert(A:FLOOKUP Yi(strlit "rlp_put_u256")=FLOOKUP Yi(strlit "tx_put_u256"))by(vm_compute;reflexivity).
rewrite A;reflexivity. }
rewrite Equal,Call;exact Step.
Qed.
End Qcga.

Module Qdjp.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import Qb0 QcN QbIX.
Definition Yi1X:=match declaration_named(strlit "payload_len")(Yh guestFn_encode_header)with
| Some p=>p|None=>Skip end.
Lemma Yi2o {F} (s t:state 64 F) (base:word 64)ret:
code s=Yi ->Ya s(strlit "buf")base ->w2n base+20<dimword 64 ->
evaluate(Yi1X,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & u & Sub & Run & ->).
destruct(Yxb _ _ _ _ Sub)as(len & ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in *.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & h & z & last & Args & Look & Measure & Next & ->).
cbn[OPT_MMAP eval]in Args;unfold s1 in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
change(code s1)with(code s)in Look;rewrite C in Look.
pose proof(YaAf YaRP Ya9J(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s1))z _ C Measure)as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(L:Ya entry(strlit "payload_len")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycro entry z len h C L Measure)as(width & Small & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(start & final & V & Tail & ->).
unfold s1 in V;cbn[eval loc OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as <-;rewrite(proj1 WORD_ADD_0)in Tail.
set(dst:=(base+n2w 9-n2w width)%w).
assert(B10:w2n(base+n2w 9)%w=w2n base+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in * end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a & Call & After).
destruct(YbI _ _ _ _ _ Call Logic.I)as(args & hd & hs & sh & rv & done_ & A & Look & Header & _ & ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as <-|discriminate A].
assert(Ca:code at_start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in * end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybx2 he done_ dst rv Ca D ltac:(lia)Header)as(k & _ & _ & Gh & Mem).
rewrite evaluate_eqn in After;cbn[evaluate_body]in After.
destruct(eval(set_locals(locals at_start)done_)_)as[res|]in After;[|discriminate After];destruct(_ <=? _)in After;[injection After as _ <-|discriminate After].
split;[exact(eq_trans Gh(f_equal snd Data))|intros addr Low].
change(memory done_ addr=memory s addr);assert(Safe:w2n addr+8<=w2n dst)by lia.
exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qdjp.

Module Qcp9.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import Qb0 QcN QbIX.
Import QMr Q2I QcJ QaUl.
Import Qcga Qdjp.
Definition Ybfy {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,
mapped s ->Ya s(strlit "buf")base ->Ya s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n Yy ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma Yi2t {F} head tail a b:@YboH F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "buf")=FLOOKUP(locals s)(strlit "buf")) ->
@YNK F head a b ->@Ybfy F tail b ->@Ybfy F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(Ydl _ _ _ _ _ No E)as(u & H & End).
destruct(Head s u base top p M P Pos Hp Range H)as(q & Q & B & G & Mem).
assert(Bu:Ya u(strlit "buf")base)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YP _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Gt & K).
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma Yi2s {F} head tail a b:@YboH F head ->framed(strlit "buf")head=true ->
@YNK F head a b ->@Ybfy F tail b ->@Ybfy F(Seq head tail)a.
Proof. intros No Fr;apply Yi2t;[exact No|intros s t E;exact(Ybl _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma Yf6x {F} head tail a b:falls_through head=true ->framed(strlit "buf")head=true ->
@YNK F head a b ->@Ybfy F tail b ->@Ybfy F(Seq head tail)a.
Proof. intros Fh;apply Yi2s;intros s t v E;exact(Yih _ Fh _ _ _ E). Qed.
Lemma Yi2u {F} call tail a b:falls_through call=true ->framed(strlit "buf")call=true ->
@YNK F(Seq call cursor_advance)a b ->@Ybfy F tail b ->@Ybfy F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite Ye6t in E.
eapply(Yf6x(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Definition Yd9v:=match Yh guestFn_encode_header with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ tail)))=>tail|_=>Skip end.
Local Ltac header_size:=intros st v Read;first[exact(Yhm _ _ _ Read)|injection Read as <-;eexists;reflexivity].
Local Ltac header_pair:=first[apply Yi1Q;[header_size|vm_compute;discriminate || reflexivity|vm_compute;reflexivity]|
apply YcHu;vm_compute;reflexivity|apply Yi2C;vm_compute;reflexivity].
Theorem Yi1T {F}:@Ybfy F Yd9v(heapEnd+40).
Proof.
unfold Yd9v;cbv beta iota zeta delta[Yh guestFn_encode_header body].
repeat lazymatch goal with |-Ybfy(Seq(Call _ ?f ?args)(Seq _ _))_=>
eapply(Yi2u(Call _ f args));[reflexivity|reflexivity|header_pair|]end.
eapply Yf6x;[reflexivity|reflexivity| |].
- eapply YcfC;[shelve|eapply Ybnx;[header_pair|header_pair]].
- intros s t base top p ret M Buf P Pos Hp Range E;apply(Yi2o s t base ret(proj1 M)Buf);[change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia|exact E].
Unshelve. vm_compute;discriminate || reflexivity.
Qed.
End Qcp9.

Module QaFy.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import Qb0 QcN QbIX.
Import QMr Q2I QcJ QaUl.
Import Qcga Qcp9 Qabb Qad QhD QbL.
Theorem Yf6m {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_encode_header,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 1024))) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ptr Ok E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Alloc & Run & ->).
cbn[OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 1024)v(proj1 M)eq_refl Alloc)as(base & At & Room & Limit & -> & Mem & Glob)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;unfold Yo in Ptr;rewrite Ptr in At;injection At as <-.
set(top:=Yaa hp(n2w 1024))in *;specialize(Room Ok);change(w2n hp+1024<=w2n top)in Room.
lazymatch type of Run with evaluate(_,?en)=_=>set(buf:=en)in * end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p & u & V & Bind & ->).
change(eval buf(increment(strlit "buf")(n2w 9))=Some p)in V.
rewrite(Ybc buf(strlit "buf")hp(n2w 9)Buf)in V;injection V as <-.
set(p:=(hp+n2w 9)%w)in *;set(first:=set_var(strlit "p")(ValWord p)buf)in *.
assert(P:Ya first(strlit "p")p)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mf:mapped first)by(exact(YP _ _ _ _ Alloc M)).
assert(Pos:w2n p=w2n hp+9)by(unfold p;apply Yq;pose proof(w2n_lt top);lia).
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(args & fn & params & sh & val & mid & done_ & A & Look & Byte & Body & ->).
destruct(Yf6g first mid _(panLang.Const(n2w 32))args fn params sh val p Mf P ltac:(change(w2n Yy)with 2952790016 in Ok;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros x[= <-];eexists;reflexivity)A Look Byte)as(k & Lo & End & -> & G & Older).
lazymatch type of Body with evaluate(_,?en)=_=>set(width:=en)in * end.
destruct(YaB cursor_advance Yd9v width done_ ret eq_refl Body)as(next & Advance & R).
destruct(YaS8 first mid next p k P Advance)as(Q & Gn & Mn).
assert(Bn:Ya next(strlit "buf")hp).
{ unfold Ya;rewrite(Ybl(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I).
unfold width,first;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(H:globals next=globals s |+ (strlit "heap_ptr",ValWord top))by(exact(eq_trans Gn(eq_trans G Glob))).
assert(Mnxt:mapped next)by(exact(YP _ width _ _ Advance(YP _ _ _ _ Byte Mf))).
assert(Space:w2n Yy+512<heapEnd /\heapEnd+512<dimword 64)by(split;vm_compute;reflexivity).
assert(Cap:w2n p+k<=heapEnd+40)by(unfold YabJ in End;lia).
assert(Qn:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(Yi1T next done_ hp top _ ret Mnxt Bn Q ltac:(lia)ltac:(rewrite H,FLOOKUP_UPDATE;reflexivity)ltac:(lia)R)as(Gt & W).
split;[exact(eq_trans Gt H)|intros addr Low;change(memory done_ addr=memory s addr);rewrite W,Mn by exact Low;rewrite Older by lia;change(memory z addr=memory s addr);rewrite Mem;reflexivity].
Qed.
End QaFy.

Module QbFM.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import Qb0 QcN QbIX.
Import QMr Q2I QcJ QaUl.
Import Qcga Qcp9 Qabb Qad QhD QbL.
Import alignment.
Import Qam QaFy Q3z QbY Qff Q55 QaL Qdw QlM QJ6 Qa0.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].

Import Qbe QfI Qag.
Definition YdDy:=match Yh guestFn_block_rlp_length with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ r))=>r|_=>Skip end.
Example length_reads_checked:arithmetic_read_only(arithmetic_reader 8)YdDy=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdjW {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_block_rlp_length,s)=(Some(panSem.Return ret),t) ->
Yo t hp /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YM5 L)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & enc & ps & sh & v & mid & end_ & _ & Find & Encode & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(Yf6m(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G & W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
change(evaluate(Seq(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YdDy,entry)=(Some(panSem.Return ret),end_))in Tail.
destruct(YaB(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YdDy entry end_ ret eq_refl Tail)as(r & Release & End).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(Mark:Ya entry(strlit "mark")hp)by(unfold entry,marked,Ya;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yabp entry r hp C Mark Release)as(_ & Mem & Gr).
pose proof(Ydf _(YbP 8)YdDy length_reads_checked r end_ _(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)End)as Data.
pose proof(f_equal fst Data)as E;change(memory end_=memory r)in E;pose proof(f_equal snd Data)as Gl;change(globals end_=globals r)in Gl.
split;[change(FLOOKUP(globals end_)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,Gr,FLOOKUP_UPDATE;reflexivity|].
intros a Low;change(memory end_ a=memory s a);rewrite E,Mem;exact(W a Low).
Qed.
End QbFM.

Module Qgh.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaM QaC Qat Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YI4 {F} root(start s t:state 64 F)key sh f args q ret:
reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q(set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros At Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & mid & last & A & L & Get & End & Exit).
destruct(YAU _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & Visit & Get1 & Post & End1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;reflexivity]]]]]].
Qed.
Lemma Yjk {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->Yl t=Yl s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_ <=? 32);[intros[= _ <-];reflexivity|discriminate].
Qed.
Open Scope N_scope.
Lemma Yfgo {F} root(start s t:state 64 F)key sh f arg p val psh ret:
reached root start(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)))s ->
FLOOKUP(code s)f=Some([(strlit "addr",One)],(p,psh)) ->Ya s arg val ->
evaluate(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)),s)=(Some(panSem.Return ret),t) ->
exists en fin v,reached root start p en /\Ya en(strlit "addr")val /\Yl en=Yl s /\
evaluate(p,en)=(Some(panSem.Return v),fin) /\Yl t=Yl fin.
Proof.
intros At Decl K Run;destruct(YI4 _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & v & mid & last & A & L & Visit & Body & _ & End & Exit).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in K;rewrite K in A;injection A as <-.
unfold lookup_code in L;rewrite Decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,mid,v end;split;[exact Visit|split;[reflexivity|split;[reflexivity|split;[exact Body|]]]].
rewrite Exit,(Yjk _ _ _ _ End);reflexivity.
Qed.
End Qgh.

Module QaEu.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import Qb0 QcN QbIX.
Import QMr Q2I QcJ QaUl.
Import Qcga Qcp9 Qabb Qad QhD QbL.
Import alignment.
Import Qam QaFy Q3z QbY Qff Q55 QaL Qdw QlM QJ6 Qa0.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Theorem YkP9 {F}(s t:state 64 F)hp st pad frontier out ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_header_hash,s)=(Some(panSem.Return ret),t) ->
Yo t hp /\forall frame,owned_below frame hp ->YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M H Cap(St & Pad & As & Ap & Gap & Room)Out Fit Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YM5 L)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & enc & ps & sh & v & mid & end_ & _ & Find & Encode & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(Yf6m(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G & W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YaB digest_header_call _ entry end_ ret eq_refl Tail)as(u & Hash & Done).
destruct(YaB(discard "heap_release"[loc "mark"])_ u end_ ret eq_refl Done)as(r & Release & Exit).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(S:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(P:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(O:Ya entry(strlit "out")out)by(unfold Ya,entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));unfold entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yabp u r hp(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)Mark Release)as(_ & Mem & Gr).
apply YaDL in Exit;subst end_.
split;[change(FLOOKUP(globals r)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gr,FLOOKUP_UPDATE;reflexivity|].
intros frame Below Perm Own;destruct(Ydyv entry u _ _ _ C Hash)as(n & Len).
change(holds frame(memory r));rewrite Mem.
eapply(YbmN entry u(encoded_part 0)(encoded_part 1)(loc "out")st pad out n C S P O Len As Ap);[pose proof(w2n_lt pad);lia|pose proof(w2n_lt frontier);lia|exact Fit|exact Hash|exact Perm|].
apply(YaHi frame hp(memory s) (memory entry));[exact W|exact Below|exact Own].
Qed.
End QaEu.

Module Qgm.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO.
Import QdB QJ QagT QaM QQ Qaa Qak QaP QY Qa89 Qa8.
Import QfM Q3z Qbc Qa0 QbY QPi.
Import QaSm Qbk3 QcJ Qad Qae QaS.
Import Qb8j QaF3 QbqO QcF Qan Qba Qc8 Qah Qab.


Import Qne QaJ QnH Qc2 QbmR Qbd.

Import asm.
Import QbI0 QbFM QfQ Qgh QbD Qam QcQ Qir QaEu.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match Ybfv with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:Ybfv=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:
Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->
w2n size<=8388608 /\reached(Seq reject_size indexed_transactions)s indexed_transactions s /\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with
|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_ && _)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem YhL8 {F}(s t:state 64 F)hp ret:
mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yy ->Ycw s hp ->YaG(w2n hp)(globals s) ->
evaluate(YM7,s)=(Some(panSem.Return ret),t) ->
exists u fin size,reached YM7 s indexed_transactions u /\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
Ya u(strlit "bl")size /\w2n size<=8388608 /\YaG(w2n hp)(globals u) /\Ycw u hp.
Proof.
intros M H Hi R Credit E.
destruct(Ygpp F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)
as(en & end_ & Site & Body & Hh & (base & Hp & Floor & Fit) & Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydm YM7=true)by(vm_compute;reflexivity).
assert(Re:Ycw en hp).
{ apply(Yqm s en hp hp R(N.le_refl _));[exact(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ Site Body)as(vs & p & ls & rt & v & mid & last & Args & L & In & Call & Post & Tail & Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(Ye4 v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdjW st mid base _ Me Hp Fit Call)as(Ptr & Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap & Step & Run).
exists u,last,size;split;[exact(Yn _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
apply(Yqm en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End Qgm.

Module QfV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QamS Qav QaB QPi.
Definition Yac0: list(exp 64):=[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")].
Definition Yv8:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")Yac0)Yv8.
Proof. reflexivity. Qed.
End QfV.

Module Qdjq.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QaY QQ QSJ Qbk0 Qbc QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Yd5w(validator address amount:exp 64) :=
Seq(YXq validator) (Seq(Seq(Yb7o address 20)cursor_advance) (YXq amount)).

Theorem YlNI {F} (s t:state 64 F)p validator address amount:
mapped s -> Ya s(strlit "p")p -> w2n p+160<dimword 64 ->
evaluate(Yd5w validator address amount,s)=(None,t) ->
exists n,23<=n<=39 /\ Ya t(strlit "p")(p+n2w n)%w /\
globals t=globals s /\ YdA s t(w2n p)n.
Proof.
intros M P Room E.
destruct(Ya3 _ _ _ _ E)as(u & First & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & Address & Amount).
destruct(Ya3 _ _ _ _ Address)as(z & Call & Advance).
destruct(YbmM _ _ _ _(proj1 M)P ltac:(lia)First)
as(a & A & Pu & Gu & Mu).
assert(U:w2n(p+n2w a)%w=w2n p+a)by(apply Yq;lia).
pose proof(YP _ _ _ _ First M)as M1.
destruct(YdvI _ _ _ _ _ 20 M1 Pu ltac:(lia)ltac:(rewrite U;lia)Call Advance)
as(Pv & _ & Gv & Mv & _).
change(Ya v(strlit "p")((p+n2w a)+n2w 21)%w)in Pv.
change(YdA u v(w2n(p+n2w a)%w)21)in Mv.
assert(V:w2n((p+n2w a)+n2w 21)%w=w2n p+a+21)by(rewrite Yq by(rewrite U;lia);lia).
pose proof(YP _ _ _ _ Address M1)as M2.
destruct(YbmM _ _ _ _(proj1 M2)Pv ltac:(rewrite V;lia)Amount)
as(b & B & Pt & Gt & Mt).
exists(a+21+b);split;[lia|split].
- rewrite <- !word_add_n2w, !WORD_ADD_ASSOC;exact Pt.
- split;[congruence|intros x H;rewrite Mt by(rewrite V;lia);rewrite Mv by(rewrite U;lia);apply Mu;lia].
Qed.
End Qdjq.

Module QXD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import QaP.
Import Ast.
Import QN QT QU QaB QQ Qbc QSJ QSK Qbk0 Qdjq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd5q :=
match Yh guestFn_encode_withdrawal_rlp with
| DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ rest))) => rest
| _ => Skip end.
Definition Yfjk :=
match Yd5q with
| Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ tail))))) => tail
| _ => Skip end.

Lemma YgsO {F} (s u t:state 64 F)a b:
evaluate(a,s)=(None,u) -> evaluate(b,u)=(None,t) -> evaluate(Seq a b,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem YlOs {F} (s t:state 64 F)p ret:
mapped s -> Ya s(strlit "p")p -> w2n p+160<dimword 64 ->
evaluate(Yd5q,s)=(Some(panSem.Return ret),t) ->
exists u n,evaluate(Yfjk,u)=(Some(panSem.Return ret),t) /\
mapped u /\ FLOOKUP(locals u)(strlit "buf")=FLOOKUP(locals s)(strlit "buf") /\
23<=n<=39 /\ Ya u(strlit "p")(p+n2w n)%w /\
globals u=globals s /\ YdA s u(w2n p)n.
Proof.
intros M P Room Run.
cbv[Yd5q Yh guestFn_encode_withdrawal_rlp body]in Run.
do 6(lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_ => let a:=fresh "head" in let h:=fresh "Step" in destruct(YaB p q st t ret eq_refl Run)as(a & h & Rest);clear Run;rename Rest into Run end).
lazymatch type of Step with evaluate(Call _ _[_;?validator],_)=_ =>
lazymatch type of Step1 with evaluate(Call _ _[_;?addr;_],_)=_ =>
lazymatch type of Step3 with evaluate(Call _ _[_;?amount],_)=_ =>
assert(Fields:evaluate(Yd5w validator addr amount,s)=(None,head4))by
(unfold Yd5w,YXq;repeat first[eassumption|eapply YgsO]);
destruct(YlNI _ _ _ _ _ _ M P Room Fields)as(n & B);
exists head4,n;split;[exact Run|split;[exact(YP _ _ _ _ Fields M)|split;[exact(Ybl(strlit "buf") (Yd5w validator addr amount)eq_refl _ _ _ Fields Logic.I)|exact B]]]
end end end.
Qed.
End QXD.

Module QIJ.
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
Import QN QQ Qat Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Lemma Yb4x {F}(s t:state 64 F)key e tail(size hp:word 64):
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s e=Some(ValWord size) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(None,t) ->
exists(b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
Yo b(Yaa hp size) /\w2n hp+w2n size<=w2n(Yaa hp size) /\w2n(Yaa hp size)<=w2n Yy /\
evaluate(tail,b)=(None,fin) /\memory t=memory fin /\globals t=globals fin /\globals b=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp size)) /\t=YcP s fin key.
Proof.
intros M H Fit V E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z size val(proj1 M)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YP _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl(conj Gl eq_refl)))))).
Qed.
End QIJ.

Module Qa71.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QBU Qa0 Qabd Qdl Qik Qav QcN Qmo Qee.
Definition YaoL:exp 64:=Panop Mul[loc "cnt";loc "sz"].
Definition YeZ1:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YaoL].

Theorem YkIq {F}(s t:state 64 F)blob len:
mapped s ->Ya s(strlit "blob")blob ->eval s YaoL=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate(YeZ1,s)=(None,t) ->
w2n len<=heapEnd+31 /\locals t=locals s /\globals t=globals s /\YdA s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yq;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YzT YeZ1 eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(Yhv _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YaoL]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(loc "p"))as[v|]in Args;[injection Args as <-|discriminate].
rewrite(proj1 M)in Look;destruct(YeHk _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycsu en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite <-Pos;apply(Qee.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p")YaoL(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qa71.

Module QcTQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU QaC QaY.
Open Scope N_scope.
Local Opaque evaluate.

Definition YfFy(f:N->N->N)(x y:option N):option N:=
match x,y with Some a,Some b=>Some(f a b)|_,_=>None end.

 
Fixpoint counter_ceiling(key:mlstring)(p:prog 64):option N:=
match p with
| Seq a b=>YfFy N.add(counter_ceiling key a)(counter_ceiling key b)
| If _ a b=>YfFy N.max(counter_ceiling key a)(counter_ceiling key b)
| Dec name _ _ q|DecCall name _ _ _ q=>if decide(name=key)then None else counter_ceiling key q
| _=>counter_effect key p
end.
End QcTQ.

Module Qb8k.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcTQ Qdf QaP.
Definition YgTe:=match Yh guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YdRM:=match YgTe with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition Ya8l:=match YdRM with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")Ya8l=Some 1 /\counter_effect(strlit "i")Ya8l=Some 1.
Proof. vm_compute;auto. Qed.
End Qb8k.

Module Qa6B.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb8k Qa71 QaJ QaF QaY.
Definition YdRP:=match Ya8l with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _(Seq(If _ yes _)_)))))))=>yes|_=>Skip end.
Definition YdRO:=match YdRP with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition YgTg:=match YdRO with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YdRQ:exp 64:=Op asm.Add[YaoL;Const(n2w 8)].
Example request_blob_shape:YdRP=DecCall(strlit "blob")One(strlit "alloc")[YdRQ]YdRO /\
YdRO=Seq(StoreByte(loc "blob")(loc "i"))(Seq YeZ1 YgTg).
Proof. split;reflexivity. Qed.

Lemma YeZ2 {F}(s t:state 64 F):locals t=locals s ->eval t YaoL=eval s YaoL.
Proof. intros L;unfold YaoL;cbn[loc eval OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma YkIx {F}(s t:state 64 F)buf:
locals t=locals s |+(strlit "blob",ValWord buf) ->eval t YaoL=eval s YaoL.
Proof. intros L;unfold YaoL;cbn[loc eval OPT_MMAP];rewrite L,!FLOOKUP_UPDATE;reflexivity. Qed.

Theorem YkIr {F}(s t:state 64 F)base n blob bytes:
Ya s(strlit "arr")base ->Ya s(strlit "n")n ->Ya s(strlit "blob")blob ->
eval s YaoL=Some(ValWord bytes) ->evaluate(YgTg,s)=(None,t) ->
let slot:=(base+n*n2w 16)%w in
locals t=locals s |+(strlit "n",ValWord(n+n2w 1)%w) /\globals t=globals s /\
memory t slot=Word blob /\memory t(slot+n2w 8)%w=Word(bytes+n2w 1)%w /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base Nn Blob Bytes Run;cbn zeta.
destruct(Ya3 _ _ _ _ Run)as(u & A & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & B & Adv).
destruct(Ybi _ _ _ _ A)as(Lu & Gu);destruct(Ybi _ _ _ _ B)as(Lv & Gv).
set(slot:=(base+n*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de _,s)=_ =>
assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity)end.
destruct(YbE _ _ _(loc "blob")_ _ D Blob A)as(_ & Wa & Fa).
lazymatch type of B with evaluate(Store ?de _,u)=_ =>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity)end.
assert(Bu:eval u YaoL=Some(ValWord bytes))by(rewrite(YeZ2 s u Lu);exact Bytes).
assert(V:eval u(Op asm.Add[YaoL;Const(n2w 1)])=Some(ValWord(bytes+n2w 1)%w))by(cbn[eval OPT_MMAP];rewrite Bu;reflexivity).
destruct(YbE _ _ _ _ _ _ D' V B)as(_ & Wb & Fb).
assert(Ne:slot<>(slot+n2w 8)%w)by(intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate).
destruct(YcU _ _ _ _ Adv)as(val & Inc & ->);cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,Nn in Inc;injection Inc as <-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End Qa6B.

Module QcCt.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QIJ Qa71 Qa6B Qae Qad QaC QaY.
Theorem YhwE {F}(s t:state 64 F)hp base n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->
evaluate(YdRP,s)=(None,t) ->
exists len next,let slot:=(base+n*n2w 16)%w in
w2n hp+w2n len+8<=w2n next /\w2n next<=w2n Yy /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
Ya t(strlit "n")(n+n2w 1)%w /\memory t slot=Word hp /\memory t(slot+n2w 8)%w=Word(len+n2w 1)%w /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr Nn E;rewrite(proj1 request_blob_shape)in E.
assert(Valid:exists len,eval s YaoL=Some(ValWord len)).
{ destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & Args & _).
change(OPT_MMAP(eval s)[Op asm.Add[YaoL;Const(n2w 8)]]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;destruct(eval s YaoL)as[[[len]| |]|]eqn:V in Args;try discriminate Args;eauto. }
destruct Valid as(len & Bytes).
assert(A:eval s YdRQ=Some(ValWord(len+n2w 8)%w))by(unfold YdRQ;cbn[eval OPT_MMAP];rewrite Bytes;reflexivity).
destruct(Yb4x s t(strlit "blob")YdRQ YdRO _ hp M H Cap A E)
as(b & fin & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb & Exit).
rewrite(proj2 request_blob_shape)in Body;destruct(Ya3 _ _ _ _ Body)as(u & Tag & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & Copy & Pub).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YDQ(loc "blob")(loc "i")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu & Gu & Bu).
assert(Bu':Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(U:eval u YaoL=Some(ValWord len))by(rewrite(YeZ2 b u Lu),(YkIx s b hp Lb);exact Bytes).
destruct(YkIq u v hp len(YP _ _ _ _ Tag Mb)Bu' U Cap Copy)as(Small & Lv & Gv & W).
assert(Now:w2n(len+n2w 8)%w=w2n len+8)by(apply Yq;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
assert(Bv:Ya v(strlit "blob")hp)by(unfold Ya;rewrite Lv;exact Bu').
assert(Av:Ya v(strlit "arr")base)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Arr).
assert(Nv:Ya v(strlit "n")n)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Nn).
destruct(YkIr v fin base n hp len Av Nv Bv ltac:(rewrite(YeZ2 u v Lv);exact U)Pub)
as(Lf & Gf & C0 & C8 & Keep).
exists len,(Yaa hp(len+n2w 8)%w);cbn zeta;split;[lia|split;[exact Limit|split;[rewrite Gt,Gf,Gv,Gu,Gb;reflexivity|split]]].
- rewrite Exit;apply YcI;[discriminate|unfold Ya;rewrite Lf,FLOOKUP_UPDATE;reflexivity].
- split;[rewrite Mt;exact C0|split;[rewrite Mt;exact C8|intros a Low X Y;rewrite Mt,Keep by assumption;rewrite W by(left;lia);rewrite Bu by(left;lia);exact(f_equal(fun m=>m a)Mem)]].
Qed.
End QcCt.

Module QcTR.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcCt Qb8k Qa6B QaC QaY Qag Qcv QaP QXD Qbd.
Definition Yc5H:=match Ya8l with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a(Seq b(Seq c(Seq d _))))))=>Seq a(Seq b(Seq c d))
|_=>Skip end.
Definition Yh1M:=If(Cmp asm.NotEqual(loc "cnt")(Const(n2w 0)))YdRP Skip.
Theorem YkJa {F}(s t:state 64 F)base n:
mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(Ya8l,s)=(None,t) ->
exists b v:state 64 F,mapped b /\memory b=memory s /\globals b=globals s /\Ya b(strlit "arr")base /\Ya b(strlit "n")n /\
evaluate(Yh1M,b)=(None,v) /\memory t=memory v /\globals t=globals v /\
(forall x,Ya v(strlit "n")x ->Ya t(strlit "n")x).
Proof.
intros M Arr Nn Run.
do 3(let x:=fresh "value" in let u:=fresh "out" in destruct(YdH _ _ _ _ _ _ Run)as(x & u & _ & Next & ->);clear Run;rename Next into Run).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
do 4(let u:=fresh "phase" in let a:=fresh "Guard" in destruct(Ya3 _ _ _ _ Run)as(u & a & Next);clear Run;rename Next into Run).
destruct(Ya3 _ _ _ _ Run)as(v & Choose & Inc).
assert(Width:evaluate(Yc5H,entry)=(None,phase2))by(unfold Yc5H;repeat first[eassumption|eapply YgsO]).
pose proof(Yf6 no_reads YgZ Yc5H eq_refl entry phase2 None(proj1 M)Width)as Data.
destruct(YcU _ _ _ _ Inc)as(x & _ & ->).
exists phase2,v;split;[exact(YP _ _ _ _ Width M)|split;[exact(f_equal fst Data)|split;[exact(f_equal snd Data)|split]]].
- unfold Ya;rewrite(Ybl(strlit "arr")Yc5H eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Arr.
- split;[unfold Ya;rewrite(Ybl(strlit "n")Yc5H eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn|].
split;[exact Choose|split;[reflexivity|split;[reflexivity|]]].
intros w W;do 3(apply YcI;[discriminate|]);apply Yav;[discriminate|exact W].
Qed.
End QcTR.

Module QJi.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Import QbIY.
Import Qef.
Example block_index_workspace_checks:
List.forallb(YaE YGY YFF)(functions guestAst)=true /\
List.forallb(YaE YGY writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcIA {F} a b(s u:state 64 F)p:code s=Yi ->YGY(Seq a b)=false ->excludes_site YGY YFF a=true ->
YGY p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 block_index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YhLy {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YGY p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaG(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIA Yf2 _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YcIA Ymg _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YcIA YmB _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YcIA mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YcIA YBP _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7B d e hp(proj1 Md)Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable YGY(proj2 block_index_workspace_checks)p u T5 Mark)as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QJi.

Module QC9.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.

Import QBu Qc8 Qef Qba Qan Qab Qdb QaS.
Import Qdo QJi Qdj.
Theorem Ylj1 {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists key bs,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YhLy start u YMT M Base eq_refl Visit)as(key & Startup & _ & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists key,bs;split;[exact Startup|];split;[|exact Low];rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End QC9.

Module QHc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QC9 Qdj.
Theorem YcI9 input ctxt s0 k st p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->reached Yec st p u ->
exists key bs,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(Ylj1 start _ _ _ M(Yad _ _ _ D)E Run)as(key & bs & Key & Bs & Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init)To));exact Bs.
Qed.
End QHc.

Module QaAc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QC9 Qdj.
Import QHc QHX QanQ.
Definition YcTV(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition Yc0s f:=YLF f &&negb(bool_decide(f=strlit "build_mpt_indexed" \/ f=strlit "payload_header")).
Example index_row_after_init_checks:
forallb(cut_entry Yd6 YcTV Yc0s)(functions guestAst)=true /\
Ye0 Yd6 YcTV Yc0s QG.entry_call=true /\
Ye0 Yd6 YcTV Yc0s YkH=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yez1 input ctxt s0 k row:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YkH row ->
exists key bs,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals row)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Seen;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct index_row_after_init_checks as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Seen)as(q & st & Mark & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcI9 input ctxt s0 k st YkH row D Reach Sub)as(key & bs & K & B & Low).
destruct(Ybtc start row YkH M(Yad _ _ _ D)eq_refl Seen)as(actual & A & Here & _).
change(FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key))in K;rewrite A in K;injection K as <-.
exists actual,bs;auto.
Qed.
End QaAc.

Module Qcgb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QCa QaX Qee Qfk Qdl QaB Qik.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition empty_digest_copy:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition nonempty_root_hash:=match Yh guestFn_mpt_root with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:
code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros C H Root Out Fit Eval;destruct(returned_decl _ _ _ _ _ _ _ Eval)as(v & last & Read & Tail & ->).
destruct(YaEa s v Read)as(m & old & Key & Cell & ->);unfold Ya in Key;rewrite H in Key;injection Key as <-.
rewrite Root in Cell;injection Cell as <-.
set(entry:=set_var(strlit "root")(ValWord(n2w 0))s)in *.
assert(K:Ya entry(strlit "root")(n2w 0))by(unfold Ya,entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite K in Tail.
change(match evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry)with |(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(nonempty_root_hash,z)end=(Some(panSem.Return ret),last))in Tail.
destruct(evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry))as[[r|]z]eqn:Done in Tail.
- injection Tail as -> <-.
destruct(YaB empty_digest_copy(panLang.Return(panLang.Const(n2w 0)))entry z ret eq_refl Done)as(u & Copy & End).
destruct(Yly u z(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
assert(D:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(Qee.copy_call_range entry u(Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32))dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(Qik.globals_check_sound _ YzT empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End Qcgb.

Module QaSY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QCa QaX Qee Qfk Qdl QaB Qik.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qcgb.
Definition empty_digest_copy:=Qcgb.empty_digest_copy.
Definition nonempty_root_hash:=Qcgb.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:
code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(Qcgb.empty_index_root_around s t handle dst ret). Qed.
Theorem Yeqr {F}(s t:state 64 F)handle dst ret:
code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G & Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End QaSY.

Module QaSn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcF Qan.
Open Scope N_scope.
Section Frame.
Context(track:bool).
Definition YmN {F}(s:state 64 F)(hp:word 64):=if track then Ycw s hp else True.
Lemma YabQ {F}(s t:state 64 F)(hp next:word 64):
YmN s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YmN t next.
Proof.
unfold YmN;destruct track;[apply Yqm|auto].
Qed.
End Frame.
End QaSn.

Module QcTS.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QaZJ QaF Qtq QbM2.
Import QcF QahQ.
Lemma Yf0R(track:bool) {F}(s t:state 64 F)h hp live kinds node offsets p ret hdr:
YdT s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=Yde(kinds node)) ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(p,s)=(ret,t) ->globals t=globals s ->
Yva(YadC node offsets)(memory s)(memory t) ->(YmN track)t hdr.
Proof.
intros(out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & _)In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((YabQ track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros(i & Member & Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.


Theorem YiQH(track:bool) {F}(s t:state 64 F)h hp live kinds br i child a rhs hdr:
YdT s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
eval s a=Some(ValWord(Qtq.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
(YmN track)t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(Ybi _ _ _ _ E)as(_ & G).
apply((Yf0R track)s t h hp live kinds br[32+i*8] (panLang.Store a rhs)None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off[<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(YbE s t a rhs _ _ A R E)as(_ & _ & Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QcTS.

Module Qcqa.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import QcF QcTS.
Theorem Yeu5(track:bool) {F}(s t:state 64 F)h hp live kinds br v vl ptr size hdr:
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(YblW(strlit "br")v vl,s)=(None,t) ->(YmN track)t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(Ya3 _ _ _ _ Run)as(u & A & B).
destruct(YfdZ s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post & G & Loc & Away).
assert(W:QaL.Yva(QaZJ.YadC br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((Yf0R track)s t h hp live kinds br[160;168] (YblW(strlit "br")v vl)None hdr Pool In);try assumption.
intros off[<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition Ylhp {F} := @Yeu5 true F.
End Qcqa.

Module Qdjr.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import QcTS Qcqa QcF.
Theorem YiQ3(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ya9S lf k l v vl)s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->
Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->YeN s h hp live kinds key len ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(Ya9S lf k l v vl,s)=(None,t) ->(YmN track)t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn[YbQB extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w /\Ya en(strlit "nlen")(len-n2w 1)%w /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
pose proof Pool as(out0 & dst0 & sec0 & Hp0 & _ & _ & Room0 & _).
destruct(YSf start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as <-.
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros q[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Yado en z hp ret(YN _ _(proj1 M)_ _ Enter)Hp0 Cap Sc Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(YmN track)z hdr).
{ apply((YabQ track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(Ybzk start en z h hp live kinds _ _ ptr size ret M B Enter Pool(Ye9y s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> & New & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Keys:Ya after lf hp /\Ya after(strlit "br")br /\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf & N & Key).
destruct(Keep key len Buf)as((Alt & _) & _);destruct Alt as[Bad|(Fit & Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(Ybzd after key Bytes)as(i & I & Byte).
pose proof(Ydai after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (FitOld & _) & _).
assert(Old:forall n,live n ->Yg6 kinds hp leaf_block n=kinds n).
{ intros n H;unfold Yg6;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
exact((YiQH track)after u h(Yaa hp(n2w 64))(fun x=>live x \/x=hp)(Yg6 kinds hp leaf_block)br i hp _(Var Local lf)hdr New(or_introl In) (eq_trans(Old br In)Kind)I Low Tz Addr Leaf Write).
Qed.
End Qdjr.

Module Qdjs.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qdjr Qcqa Qamj QcF.
Lemma Yf0S(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Y6J lf k l v vl)s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->YahS s h hp live kinds k l v vl ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(Y6J lf k l v vl,s)=(None,t) ->(YmN track)t hdr.
Proof.
intros M B Site P In Kind Br FB FK(key & len & ptr & size & K & L & V & VL & Buf)Low Table Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold Y6J in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrz _ _ _ _ G)in Run;exact((Yeu5 track)s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(Yn1 _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((YiQ3 track)start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.


Theorem YiRt(track:bool) {F}(start s t:state 64 F)h hp live kinds ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->
YdT s h hp live kinds ->
YahS s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
YahS s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
(YmN track)t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof Pool as(out & dst & sec & H0 & _ & _ & Room & _).
destruct(YSf start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(Yaqk en z hp val(YN _ _(proj1 M)_ _ Enter)H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(YmN track)z hdr).
{ apply((YabQ track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(Ydac start en z h hp live kinds val M B Enter Pool Alloc)as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=Y6J(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=Y6J(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaB one _ entry u ret eq_refl Tail)as(x & A & T1).
destruct(YaB two _ x u ret eq_refl T1)as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yaa hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Yg6 kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Yg6;destruct(decide _);congruence).
assert(F1:YahS entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcEc;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YahS entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcEc;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
pose proof((Yf0S track)start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 Low Tz A)as Tx.
destruct(YdYx start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 A)as(h1 & live1 & ks1 & P1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YahS x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcEc;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
pose proof((Yf0S track)start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Low Tx B2)as Ty.
destruct(YdYx start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 B2)as(h2 & live2 & ks2 & P2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
exact Ty.
Qed.
End Qdjs.

Module Qb8l.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import QagV QaXz QaIg QaTy Qfk.
Import QcF.
Theorem YdwD(track:bool) {F}(start s t:state 64 F)h hp live kinds nib len child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->
YdT s h hp live kinds ->YeN s h hp live kinds nib len ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->Ygq live child ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(YmN track)t hdr.
Proof.
intros M B Site Pool(Data & Low)Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(YSf start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Sc:YBo(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaNP s t hp ret C Hp Cap Sc Run)as Fresh.
destruct Fresh as(_ & _ & _ & Gl & Away).
apply((YabQ track)s t hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition Yg9f {F} := @YdwD true F.
Theorem YiQ7(track:bool) {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret hdr:
let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
YdT s h hp live kinds ->YeN s h hp live kinds nib len ->Ygq live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->(YmN track)t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(YaDP s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(YmN track)u hdr ->(YmN track)t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E.
destruct(clock s=?0)eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _)in E;[discriminate|];injection E as <-;exact H. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(N:Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")len /\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
apply End;exact((YdwD track)start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.


Theorem YiQS(track:bool) {F}(start s t:state 64 F)h hp live kinds nib pl child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1l s ->
YdT s h hp live kinds ->YeN s h hp live kinds nib pl ->Ygq live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(Y1l,s)=(Some(panSem.Return ret),t) ->(YmN track)t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in Y1l in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(YmN track)t hdr).
{ intro R;destruct(Yly s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(YccE s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
eapply((YiQ7 track)start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End Qb8l.

Module QazZ.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QamG QabW QagV QcJ.
Import Qaj8 Qdjs Qb8l QcF.
Theorem YiQR(track:bool) {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YanK s ->
YdT s h hp live kinds ->YeN s h hp live kinds ek el ->YeN s h hp live kinds rk rl ->
Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(YanK,s)=(Some(panSem.Return ret),t) ->(YmN track)t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
let p:=eval hnf in YanK in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y1l,s)=(Some(panSem.Return ret),t))in E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;
cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];
destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yhm _ _ _ P)as(oldp & ->);destruct(Yhm _ _ _ Sz)as(oldsz & ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(F1:YahS en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Yapi s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YahS en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Yapi s h hp live kinds rk rl pl Incoming B2)]]]]. }
pose proof((YiRt track)start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(YffT start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> & next & more & ks & Post & Live & _ & _ & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "ek")ek /\Ya after(strlit "pl")pl /\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
exact((YiQS track)start after u h next more ks ek pl hp ret hdr M B Site Post(Keep ek pl(YcB0 s h hp live kinds ek el pl Old B1)) (or_intror Live)X Y Z Low Tz End).
Qed.
End QazZ.

Module QaAd.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo QaaZ Qjd.
Import Qak4 QazZ QcF.
Import QAg QF1 Q89 QaJ Qag.
Definition YbiM {F}(u:state 64 F)(parent key level len:word 64):=
Ya u YbF parent /\Ya u(strlit "key")key /\Ya u(strlit "level")level /\Ya u(strlit "klen")len.
Theorem YiHz {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:
code start=Yi ->reached origin start Ybqo s ->
YdT s h hp live kinds ->Ycw s hdr ->
Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s YbF parent ->evaluate(Ybqo,s)=(None,t) ->
(Ya t(strlit "res")node /\memory t=memory s /\globals t=globals s /\YdT t h hp live kinds /\Ycw t hdr /\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->Ya s k w ->Ya t k w) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(Ysk true)u /\
YdT u h hp live kinds /\Ycw u hdr /\Ya u(strlit "node")node /\
YbiM u parent key level len /\evaluate(Ysk true,u)=(None,z) /\t=YcP s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(YA4 _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & mid & last & Args & Look & Enter & Run & _ & Site & Arm & ->).
pose proof(YN _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(YNZ(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(YIA _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")YaBV pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(YbIx s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl & -> & Bsl & Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
destruct(YTU s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P & _).
assert(T:Ycw u hdr).
{ apply(Yqm s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u YbFt=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,YbFt;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then(n2w 1:word 64)else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold Yesr in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(Yrz _ _ _ _ Guard)in Arm.
assert(Nu:Ya u(strlit "node")node)by exact N.
rewrite(YMQ _ _ _ _ _ Nu Arm);left.
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply YcI;[congruence|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(Yn1 _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End QaAd.

Module Qb8m.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Definition ext_delete_arm:=match Y3H with If _ _(If _ arm _) =>arm|_=>panLang.Skip end.
Theorem YiHy {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:
code start=Yi ->reached origin start ext_delete_arm s ->
YdT s h hp live kinds ->Ycw s hdr ->
Ya s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s YbF parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(Ya t(strlit "res")node /\YdT t h hp live kinds /\Ycw t hdr /\
(forall k w,List.In k[strlit "go";strlit "top"] ->Ya s k w ->Ya t k w)) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(Ysk true)u /\
YdT u h hp live kinds /\Ycw u hdr /\Ya u(strlit "node")node /\YbiM u parent key level len /\evaluate(Ysk true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(YxH _ _ _ _ _ _ _ _ At E)as(v & z & Read & At1 & R1 & ->).
pose proof(Yyq s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:Ya a(strlit "node")node)by exact Nd.
destruct(YxH _ _ _ _ _ _ _ _ At1 R1)as(v & mid & Read2 & Site & Run & ->).
pose proof(Yyq a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
change(reached origin start Ybqo en)in Site.
assert(S:Ya en(strlit "seg")seg /\Ya en(strlit "sl")sl /\Ya en(strlit "node")node /\Ya en(strlit "key")key /\Ya en(strlit "level")level /\Ya en(strlit "klen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S & L & N & X & Y & Z).
destruct(YiHz start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R & _ & _ & P & T & Keep)|(Fit & u & last & A & P & T & N' & Cursor & Call & _)].
- left;split;[repeat(apply YcI;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w[<-|[<-|[]]]W;repeat(apply YcI;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End Qb8m.

Module QaTD.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QcF QL0 Qb8m Qol Qwe.
Definition YadD:=match Yh guestFn_node_hash with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem Yi0V {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->reached root start(Yh guestFn_node_hash)s ->YdT s h hp live kinds ->
live node ->Ya s(strlit "node")node ->Ycw s hdr ->
(forall u,reached root start YadD u ->memory u(node+n2w 24)%w=Word(n2w 0) ->
Ya u(strlit "node")node ->YdT u h hp live kinds ->Ycw u hdr ->
forall fin,evaluate(YadD,u)=(Some(panSem.Return ret),fin) ->Ycw fin hdr) ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yyq s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YadD en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycw last hdr);apply(Cold en Next Cell);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;exact T.
Qed.
End QaTD.

Module QaXI.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import Q3z QaM ProtectedGlobal Qa2 Qa0 QaJA QaF.
Definition publish_root_digest:=match YadD with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem Ykkq {F}(s t:state 64 F)hdr node dst len ret:
code s=Yi ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "node")node ->Ya s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
Ycw s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=Word dst /\Ycw t hdr.
Proof.
intros C(St & Pad & As & Ap & Rs & Rp)Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(Yhv _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(YbE u v _(Var Local(strlit "h"))_ dst(Ybc u _ _ _ Nu)Du Store)as(_ & W & Away).
destruct(Ybi _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yly v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(Yqm s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(YbD(strlit "bs")_(@Ybw F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(Ybts s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
End QaXI.

Module QaWD.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QEE QaSY QaTD QL0 Qwe QAg QwB.
Definition Yd3k {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start YadD s ->YdT s h hp live kinds ->live node ->Ya s(strlit "node")node ->
memory s(node+n2w 24)%w=Word(n2w 0) ->Ycw s hdr ->evaluate(YadD,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Theorem YjNW {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->Yd3k root start h hdr ->reached root start nonempty_root_hash s ->
YdT s h hp live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycw z hdr).
{ apply(Yi0V root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(YaB copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(Yly u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
pose proof(Qee.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(Yqm after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qik.globals_check_sound _ YzT call eq_refl after u None C Copy);reflexivity end.
Qed.
End QaWD.

Module Qa1L.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Definition allocate_root_digest:=match YadD with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YfpI {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=Yi ->YbY s Yc3 Yc2 YF ->
Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->Ycw s hdr ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros C(St & Pad & As & Ap & Rs & Rp)Hp Bound Node Pair Low Base T E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdK(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:YbY en Yc3 Yc2 YF).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc3));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc2));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:Ycw en hdr).
{ apply(Yqm s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(Ykkq en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yy);lia)Tab Tail)as(_ & _ & Fini);exact Fini.
Qed.
End Qa1L.

Module Qa0S.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qam Qmj QcJ QapR Q1f Qc0 Qav QlM.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a & ->);destruct(Y _ eq_refl)as(b & ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem Yc6B {F} (root:prog 64)(start s t:state 64 F)node ret:
mapped start ->reached root start(Yh guestFn_node_rlp)s ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\
((memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s) \/
exists en z rv,reached root start(Yh guestFn__node_rlp_fill)en /\Ya en(strlit "node")node /\
en=set_locals(locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\
evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\
memory t=memory z /\globals t=globals z /\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(Yyq s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;destruct(Y3u entry last g early later ret eq_refl Run)as(w & G & More)end.
assert(K:Ya entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as <-.
2:{ destruct(return_pair_words entry last(Var Local(strlit "cached"))(Yle 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as <-;eauto) (Yhm entry _)More)as(a & b & -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>
change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;
destruct(YaB test _ entry last ret eq_refl More)as(u & Test & More2);
assert(Same:u=entry)by(exact(YMq _ _ entry u C Test));subst u;
destruct(YaB call end_ entry last ret eq_refl More2)as(mid & Fill & End)
end.
destruct(YbI _ _ _ _ _ Fill Logic.I)as(args & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _(Seq ?test _)_=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(Yh guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(YkY _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
destruct(return_pair_words _ last(Yle 8)(Yle 16)ret(Yhm _ _)(Yhm _ _)End)as(a & b & -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End Qa0S.

Module Qa1M.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Definition YgV5 {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start(Yh guestFn_node_rlp)s ->YdT s h hp live kinds ->
live node ->Ya s(strlit "node")node ->Ycw s hdr ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yo t next /\
w2n hdr<=w2n next /\w2n next<=w2n Yy /\YbY t Yc3 Yc2 YF /\Ycw t hdr.
Theorem YlE9 {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->YgV5 root start h hdr ->Yd3k root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Enc en z hp live kinds node val Enter Pool In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(YfpI after last hdr node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End Qa1M.

Module Qa2P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QamS Qav QaB QPi.
Import QfV QHX Qaj7 Qdf.
Definition index_root_tail:=match Yawf with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
End Qa2P.

Module Qa5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 QiB.
Definition Ycl2(p:prog 64):=match p with Dec k One(panLang.Load One _)_=>bool_decide(k=strlit "cached")|_=>false end.
Lemma YiBn:forallb(YaE Ycl2 YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiBp:forallb(YaE Ycl2 QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8A {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site Ycl2 YIr a=true ->Ycl2 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ YiBn _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YeqP {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Ycl2 p=true ->reached QG.entry_call s p u ->YaG(w2n YF)(globals u) /\YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8A Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8A Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8A YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
split;[|exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3)].
refine(Ym0 YC9 c(w2n YF)Cc _ Ycl2 YiBp Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qa5f.

Module Qa3W.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qam Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Definition Yatq {F}(s:state 64 F)hdr:=exists hp,Yo s hp /\w2n hdr<=w2n hp /\w2n hp<=w2n Yy /\
YbY s Yc3 Yc2 YF /\Ycw s hdr.
Lemma YdtG {F}(s t:state 64 F)hdr:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->Yatq s hdr ->Yatq t hdr.
Proof.
intros Mem Gl Dom(hp & Hp & Low & Fit & Scr & Tab);exists hp;split;[unfold Yo;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold YbY in *;rewrite Gl;exact Scr.
- apply(Yqm s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem YkT6 {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->
(forall s hp live kinds,reached root start(Yh guestFn_node_rlp)s ->YdT s h hp live kinds ->
w2n hp<=w2n Yy /\YbY s Yc3 Yc2 YF) ->
(forall en z hp live kinds node rv,reached root start(Yh guestFn__node_rlp_fill)en ->
YdT en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
Yatq en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->Yatq z hdr) ->
YgV5 root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(Yc6B root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
assert(Initial:Yatq s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap & Scratch);destruct Pool as(o & d & sec & Hp & _ & _ & Floor & _).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:Yatq t hdr).
{ destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- exact(YdtG s t hdr Mem Gl Dom Initial).
- apply(YdtG z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next & Facts);exists ptr,len,next;auto.
Qed.
End Qa3W.

Module Qa3X.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaWD QOc QL0 Qwe.
Theorem Yi8W {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->Yd3k origin start h hdr ->reached origin start(Yh guestFn_mpt_root)s ->
Y7X s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Cold At(hp & out & scratch & root & sec & live & kinds & Hp & Hs & K & Room & Lo & Kl & High & (Cell & Secure) & Blocks & Graph & Valid & Paths & Height)H O Low Fit T E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(Yeqr s t h dst ret C H Cell O Fit E)as(G & Before).
apply(Yqm s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:YdT s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(YaEa s v Read)as(m & old & Key & Stored & ->);unfold Ya in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Yn1 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YjNW origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End Qa3X.

Module QbmS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat Qam Qgh QbFM QJ6 QlL Qae QamS Qo5 QcF Qad QbP QQ QJ QbD QZ Qa0 Qdw Qfk QaS Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import Qa2P QaSY Qaj7 QHX QaX QlM Qav QaB QaJ QaL Qik.
Local Opaque evaluate Yi.
Theorem YfS4 {F}(s t:state 64 F)mark dst ret:
mapped s ->Yo s mark ->w2n mark<=w2n Yy ->Ya s(strlit "n")(n2w 0) ->
Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
Yo t mark /\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(av & pc & ls & rt & v & z & last & _ & Look & Get & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & b & ps & sh & h & fin & end_ & [= <-] & L & New & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ h(proj1 M)Hp Cap R S New)as((-> & Room & Limit & G & Keep) & Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & final & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq Yur index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:Ya head(strlit "i")(n2w 0))by reflexivity.
assert(N:Ya head(strlit "n")(n2w 0))by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(Yur,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YkH,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(YaB(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ head final ret eq_refl Phase)as(after & Root & Rest).
assert(Mh:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:Ya head(strlit "out")dst)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(YbI _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(C:code head=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in * end.
destruct(Yeqr root_entry mid mark dst value C eq_refl(proj1 Handle)eq_refl Fit Call)as(Gl & Before).
destruct(YaB(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ final ret eq_refl Rest)as(released & Release & End).
assert(Mark:Ya(set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yabp(set_locals(locals head)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_ & Mem & Gr).
destruct(Yly released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End QbmS.

Module Qa9j.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaWD QOc QL0 Qwe.
Import Qa3X QbmS Qc0 QlM Qav Qa2P Qam Qaj7 QHX.
Theorem Yi8X {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->Yd3k origin start h hdr ->reached origin start index_root_tail s ->
Y7X s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(YaB(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after & Root & Rest).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbI _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkY _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(Yi8W origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(YaB(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released & Release & End).
destruct(Yabp(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_ & Mem & Gr).
destruct(Yly released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(Yqm(set_locals(locals s)mid)released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End Qa9j.

Module Qa72.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qam Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j QOc.
Import QfO Qaa.
Definition YdAf {F}(start:state 64 F)h hdr(en:state 64 F):=forall z hp live kinds node rv,
reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->
YdT en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
Yatq en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->Yatq z hdr.


Theorem YlyC {F}(start s t:state 64 F)h hdr dst mark ret lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
(forall en,lower<=clock en ->YdAf start h hdr en) ->
reached QG.entry_call start index_root_tail s ->Y7X s h ->
Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycw t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Yi8X index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(YlE9 index_root_tail s h hdr Ms Low).
apply(YkT6 index_root_tail s h hdr Ms Low).
- intros u hp live kinds P(o & d & sec & Ptr & Rest).
destruct(YeqP start u(Yh guestFn_node_rlp)M Base eq_refl(Yn _ _ _ _ _ _ At P))as((next & Hp & _ & Cap) & Scr).
rewrite Ptr in Hp;injection Hp as <-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(YwH _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia)z hp live kinds node rv(Yn _ _ _ _ _ _ At Site)Pool Member N Miss Layout Run).
Qed.
End Qa72.

Module Qdjt.
Import alignment.
Import QZ.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax Qwe QRd Qdr Qxy QTn.
Import Qbed Qtq Qc2.
Import Qbee QaZ Qbz Q1f.
Import QbCa.
Import Qbk1.
Import Qjd QbyG.
Import QbFG QEE.
Import QYC QaL QaXz.
Import QadO QbFH.
Import QwB Qad3.
Import Qaa0 Qafs QO8 Qcp2 QaaK Qae2.
Import QUO QLd Qm2.
Import Qat6 QCs Qb8e QOc QapS QaS Qfk.
Theorem Yi8F {F}(s t:state 64 F)h dst w ret:
code s=Yi ->Y7X s h ->YaG(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(Y4M,s)=(Some(panSem.Return ret),t) ->Y7X t h.
Proof.
intros C(hp & out & d & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Blocks & Graph & Valid & Paths & AboveKeys)
(hp2 & P2 & _ & Hi)Dst D W E;rewrite Ptr in P2;injection P2 as <-;rewrite Dst in Key;injection Key as <-.
pose proof(w2n_lt hp)as Limit;destruct(YaZw s t dst w ret C D W ltac:(lia)E)as(k & B & _ & G & Outside).
destruct(Ycnm s t(w2n h+16)(w2n hp)kinds live Y4M(Some(panSem.Return ret))ltac:(lia)Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia))as(New & AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(Y6S h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yq by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(Yli kinds live));[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In)as Fit;pose proof(NodeLow n In)as Above.
destruct(Yat3(kinds n)n a ltac:(lia)Edge)as(Lo & _);apply Outside;right;lia.
Qed.
End Qdjt.

Module QbM9.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QUO Qcp1 Qafr Qa3V QbN.
Import QOc Qdjt.
Lemma Yc1p {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkH row ->
Ya row(strlit "m")h ->Ya row(strlit "i")i ->Y7X row h ->
follows_route[binding_tail;seq_first]YkH row indexed_set_call st ->
Ya st(strlit "m")h /\Y7X st h.
Proof.
intros M B Seen H Ix Own(b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(Ybtc start row YkH M B eq_refl Seen)as(dst & _ & Key & Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(Yi8F entry z h dst i val C Own Floor Key D W Run)].
Qed.
End QbM9.

Module QbmT.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):
Ycw s hp ->w2n hp<=w2n next -> FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycw t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty)Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as <-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst Yi evaluate.
Theorem YedL input ctxt s0 k row st hdr i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YkH row ->Ya row(strlit "i")i ->Ycw row hdr ->
follows_route[binding_tail;seq_first]YkH row indexed_set_call st ->Ycw st hdr.
Proof.
intros D start Seen Ix Own(b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(Yez1 input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaZw entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n & Limit & _ & G & Mem).
apply(block_table_storage_frame row _ hdr hdr bs Own(N.le_refl _)Bs).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals row)(strlit "bs"));rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a High _;apply Mem;right;lia.
Qed.
End QbmT.

Module Qb1T.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QUO QbfB QwB Qat6.
Import Qbec.
Import QOc QbyH QaaK.
Import alignment.
Import QWH QO8 QYC QEf.
Import QamS QHX QaEq Q8n Qaj7 QawH QauC.
Lemma Yc9c {F}(s:state 64 F)h k a b c d ls rt:
code s=Yi ->Ya s k h ->
QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H(vs & Args & Look & _);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,YaGw in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qb1T.

Module Qb1U.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Import QbCb QaqJ.
Import QcF.
Lemma Yi9A {F}(s t:state 64 F)hdr:
mapped s ->Ya s(strlit "root")(n2w 0) ->Ycw s hdr ->
evaluate(YBp,s)=(None,t) ->Ycw t hdr /\Ya t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)Y26=Some vs)in Args;unfold Y26 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_ =>
cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yeqn entry z v(proj1 M)N Run)as(-> & Mem & G).
split;[|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(Yqm s _ hdr hdr Table(N.le_refl _)).
- exact(G(strlit "bs")ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma Yjaw {F}(s t:state 64 F)hdr handle newroot ret:
Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->w2n hdr<=w2n handle ->Ycw s hdr ->
evaluate(YaKS,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros H R Low Table E;destruct(YaZ6 s t handle newroot ret H R E)as(G & _ & Mem).
apply(Yqm s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End Qb1U.

Module QcCu.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QcF QaS.
Theorem YhEd {F}(s t:state 64 F)hdr dst args:
code s=Yi ->YaG(w2n hdr)(globals s) ->Ycw s hdr ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->
exists r,Ya t dst r /\Ycw t hdr.
Proof.
intros C(hp & Ptr & Floor & Cap)Table E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _[]_ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(Ye4 val(eq_sym S))as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(Yado entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H)Leaf)as(-> & _ & _ & G & Mem).
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(Yqm s _ hdr hdr Table(N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End QcCu.

Module QcCv.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QbfD Qaae QOc Q14.
Import QcF QaS QcCu.
Definition Ydcl {F}(t:state 64 F)h:=exists r,Ya t(strlit "result")r /\Ycw t h /\inactive(strlit "go")t.
Lemma Yhgm {F}(s t:state 64 F)h r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r ->
Ycw s h ->inactive(strlit "go")s ->evaluate(YXN,s)=(None,t) ->Ydcl t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya3 _ _ _ _ E)as(u & Write & Rotate).
unfold Y2x in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrz _ _ _ _ G)in Write;rewrite(YMQ _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in * end.
pose proof(Yf6 no_reads(@YgZ F)Y8Z eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybl(strlit "result")Y8Z eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(Yqm en t h h Ready(N.le_refl _));[rewrite(f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,Ya;rewrite(Ybl(strlit "go")Y8Z eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition Yfds {F}(start:state 64 F)h p:=forall s t,reached QG.entry_call start p s ->
Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YaG(w2n h)(globals s) ->Ycw s h ->
evaluate(p,s)=(None,t) ->Ydcl t h.
Lemma Ylvc {F}(start:state 64 F)h k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->
Yfds start h p ->Yfds start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(YxH _ _ _ _ _ _ _ _ At E)as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Credit Own Run)as(r & Res & Ready & Off).
exists r;split;[now apply YcI|split;[exact Ready|apply YcI;assumption]].
Qed.
Theorem Ylvb {F}(start:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->Yfds start h Yeq.
Proof.
intros M B;unfold Yeq,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply Ylvc;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);
destruct(Ya3 _ _ _ _ Rest)as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrz _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
destruct(YhEd en last h(strlit "r")_(YN _ _(proj1 M)_ _ Leaf)Credit Own Choice)as(r & R & Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(Yhgm last t h r);[rewrite Code;exact(YN _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybl(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybl(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcCv.

Module Qdju.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QaNL Qdf QtR QaX Qfk.
Import QUO.
Import QbfD QbbP Q14.
Import QcCv QcF QaS.
Lemma YjQ2 {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(While Yff Yeq)s ->
Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->
YaG(w2n h)(globals s) ->Ycw s h ->evaluate(While Yff Yeq,s)=(None,t) ->Ydcl t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s Yff=Some(ValWord(n2w 1)))by(cbn[Yff Yyv eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yeq,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yeq eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yeq(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Ylvb start h M B(dec_clock s)u Site Nd Slot Credit Own Row)as(r & R & Ready & Off).
assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem YiAM {F}(start s t:state 64 F)h ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Ya s(strlit "node")(n2w 0) ->YaG(w2n h)(globals s) ->Ycw s h ->
evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\Ycw t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold YaBW,YaBT in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
unfold Yanw in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yff Yeq,entry))as[[o|]u]eqn:Loop.
- injection Run as -> _;exact(False_rect _(YfQ(While Yff Yeq)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
destruct(YjQ2 start entry u h M B Site N ltac:(reflexivity)ltac:(reflexivity)Credit Own Loop)as(r & R & Ready & Off).
destruct(Yly u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End Qdju.

Module Qdjv.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Import QaqJ QUO.
Import Qbk2 Q14 Qaae Q8n QbfD Qb1Q.
Import Qdju QcF QaS.
Lemma YkUk {F}(start s t:state 64 F)hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCc s ->
Ya s(strlit "root")(n2w 0) ->YaG(w2n hdr)(globals s) ->Ycw s hdr ->
evaluate(YCc,s)=(None,t) ->exists r,Ya t(strlit "root")r /\Ycw t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YiAM start entry z hdr v M B Visit N Credit Table Run)as(r & -> & Kept).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End Qdjv.

Module Qb1V.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QUO QbfB QwB Qat6.
Import Qbec.
Import QOc QbyH QaaK.
Import alignment.
Import QWH QO8 QYC QEf.
Import QapS Q8n.
Import QcF QaS Qc8 Qah Qba.
Local Opaque guestAst Yi evaluate.
Theorem Yf9C {F}(start st before:state 64 F)handle(hdr:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->
YaG(w2n hdr)(globals st) ->child_run setter_body st Yapc before ->
YaG(w2n hdr)(globals before).
Proof.
intros M B Site Hm(hp & Hp & Floor & Bound)Edge.
destruct(YaYG start st M B Site)as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEh entry z hp n val C Hp Lim En Fit Exec)as(hashed & Room & Ret & _).
destruct Ret as(_ & Next & Cap & _).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(Yaa hp(n2w(2*key_words hashed n))));lia.
Qed.
End Qb1V.

Module QbFN.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS Qdj.
Import QJE.
Import QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Import QaqJ.

Import QUO.
Import Q14 Q8n Qbk2 QbWg.
Import Qb1U Qdjv QcF QaS Qb1V QDv QapS QEX QbfB QLd Qab QaX QaM QaB QCa.
Lemma YiAL {F}(start s t:state 64 F)hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y2g s ->
Ya s(strlit "root")(n2w 0) ->YaG(w2n hdr)(globals s) ->Ycw s hdr ->
evaluate(Y2g,s)=(None,t) ->exists r,Ya t(strlit "root")r /\Ycw t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in Y2g in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBp YCc,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in * end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YBp YCc)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YBp YCc s w G))as At.
destruct(negb _)eqn:Side.
- destruct(Yi9A s t hdr(path_mapped _ _ _ _ M At)Root Table E)as(Keep & Key);exists(n2w 0);auto.
- exact(YkUk start s t hdr M B At Root Credit Table E).
Qed.
End QbFN.

Module Qdjw.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import QaUm.
Theorem YjJ5 {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(Yc6m Yb3Z _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result Yb3Z hp(globals s))as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(YaB YbKn _ u t ret eq_refl Tail)as(b & Alloc & Next).
destruct(Yr6 u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(after_hash:=Yaa out(n2w 40))in *.
assert(Hb:Yo b after_hash)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaB YbKo _ b t ret eq_refl Next)as(z & Key & End).
destruct(Yr6 b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)Ybhq=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbD k _(Ybw k 6)_ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End Qdjw.

Module Qcgc.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Import QbIY.
Import QanQ Qdjw Qam QHX.
Theorem YcHe {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->Yb04 p=true ->reached QG.entry_call start p u ->
exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YbbE Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YbbE Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YbbE YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YbbE mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YbbE YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(YP _ _ _ _ Mpt Md)as Me.
destruct(YbI _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & rt & v & fin & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn L)as ->.
destruct(YjJ5(set_locals ls(dec_clock d))fin hp v(proj1 Md)Ptr Hi Run)as(out & key & Hash & Key & Low).
destruct mpt_scratch_checks as(Ch & Sh & _);destruct mpt_index_checks as(Ck & Sk & _).
exists out,key;split;[rewrite(proj2(Yam _ _ Ch _ _ _ _(proj1 Me)Sh T5));exact Hash|split;[rewrite(proj2(Yam _ _ Ck _ _ _ _(proj1 Me)Sk T5));exact Key|exact Low]].
Qed.
End Qcgc.

Module QbCc.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import QaAc Qcgc.
Definition Ydyt {F}(s:state 64 F):=exists out bs,
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst Yi evaluate.
Theorem Yez3 input ctxt s0 k row st i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YkH row ->Ya row(strlit "i")i ->
follows_route[binding_tail;seq_first]YkH row indexed_set_call st ->Ydyt st.
Proof.
intros D start Seen Ix(b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcHe(set_clock k s0)row YkH M(Yad _ _ _ D)eq_refl Seen)as(out & scratch & Hash & K0 & Range).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(Yez1 input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaZw entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n & Limit & _ & G & Mem).
rewrite Key in K0;injection K0 as <-.
exists out,bs;change(FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs);rewrite G;split;[exact Hash|split;[exact Bs|lia]].
Qed.
End QbCc.

Module Qb8n.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QUO QbfB QwB Qat6.
Import Qbec.
Import QOc QbyH QaaK.
Import alignment.
Import QWH QO8 QYC QEf.
Import QapS Q8n.
Import QcF QaS Qc8 Qah Qba.
Local Opaque guestAst Yi evaluate.
Import QbmT QbCc QHu Qan QHB Qff Qee.
Theorem Yf9d {F}(start st before:state 64 F)handle hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->Ydyt st ->
YaG(w2n hdr)(globals st) ->Ycw st hdr ->child_run setter_body st Yapc before ->
Ycw before hdr.
Proof.
intros M B Site Hm(out & bs & Hash & Bs & OutSpan) (hp & Hp & Floor & Bound)Table Edge.
destruct(YaYG start st M B Site)as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcBc start st setter_body M B eq_refl Site)as(Layout & _).
assert(Base:w2n YF<=w2n bs).
{ destruct Table as(b & tab & G & _ & Below & _);rewrite Bs in G;injection G as <-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table(N.le_refl _)Bs).
- assert(Q:keeps_key(strlit "bs")Ydm(Yh guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(Yao _ _(proj1 block_pointer_after_init) (_,entry)C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=Yij a(memory st a)).
refine(YcqG entry z hp n val Yc3 Yc2 YF out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+ pose proof(w2n_lt bs);lia.
+ intros x ->;lia.
+ destruct Layout as(_ & _ & _ & _ & StateEnd & PadEnd);unfold YxZ;repeat split;intros x -> (Overlap & _);lia.
Qed.
End Qb8n.

Module QbfE.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QanQ QawH QauC.
Import Qa3V.

Import QLd.
Import Qafr Q9M QaX QaB QaM QQ6 QaEq Qav Qam.
Import QbfB.
Import QUO Qbec Q28 Qat6 QwB.
Import QOc Q8n QWH QO8.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\YjG(w2n hp)live kinds /\holds(Yli kinds live)(memory s) /\Ygq live root /\YuQ s(w2n hp)live kinds /\YvC s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h /\Ya s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YaKS,s)=(Some(panSem.Return ret),t) ->Y7X t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys)E.
destruct(YaZ6 s t h r ret H R E)as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(Ycnm s t(w2n h+16)(w2n hp)kinds live YaKS(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Yli kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(Yat3(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.


Import Qb8n QbCc QbFN Qb1V Qb1U QcF QaS.
End QbfE.

Module QbCd.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Definition indexed_set_call:=match YkH with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark YkH indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qaj7 Qb1T QfV QbmT QcF Qab Qaj QG QaS Qau QDv QauC.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QbFN Qc0 Qav QaEq Qam.
Import QbfE QbCc QbM9 QOc Q14 Qafr QaY QbN.
Local Opaque guestAst Yi evaluate.
End QbCd.

Module QaVU.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.
Import QbmT Qafr QcF.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdf.
Import QbCd QbfE Q14 QOc.
Definition YayV {F}(s:state 64 F)hdr h:=Y7X s h /\Ycw s hdr /\Ya s(strlit "m")h.
End QaVU.

Module QcCw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QamS Qav QaB QPi.
Import QfV QHX Qaj7 Qdf.
Definition index_root_tail:=match Yawf with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Import QaRI QbM9 QaVU QbfE QOc QapS.
End QcCw.

Module QbvW.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QabW QJ2 Qol QAJ.
Import QbM1 Qib QaP.
Import QL0 QbbP Qa5e Q14.
Lemma stored_delete_arm {F}(s t:state 64 F)h node:
code s=Yi ->Ya s(strlit "node")node ->path_returned_root s h node ->evaluate(YaAH,s)=(None,t) ->
exists r,Ya t(strlit "res")r /\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(Yf6 YaVb(@YNZ F)YaAH eq_refl s t None C E)as Obs.
pose proof(Ye1B s t h node YaAH None Own E(f_equal fst Obs)(f_equal snd Obs))as Ready.
destruct(YeEJ s t node C N E)as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply Y36 in Ready as(hp & live & ks & Pool & _);apply Y36;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import QcF Qa0 QZ QwB.
Lemma Ycnu(track:bool) {F}(s t:state 64 F)hdr h node:
code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->Ya s(strlit "node")node ->
w2n hdr<=w2n h ->(YmN track)s hdr ->evaluate(YV4,s)=(None,t) ->(YmN track)t hdr.
Proof.
intros C(hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _)Nz N Low Table E;[contradiction|].
destruct(YaHV s t node C N E)as(G & W).
destruct(Yagg s t node C N E)as(Loc & Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=Yde(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((YabQ track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Definition YeBS {F} := @Ycnu true F.
Theorem YiQN {F}(s t:state 64 F)h node hdr:
code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
Ya s(strlit "node")node ->Ya s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->Ycw s hdr ->evaluate(YiH,s)=(None,t) ->
exists r,Ya t(strlit "res")r /\Ycw t hdr /\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(Ya3 _ _ _ _ E)as(mid & Reset & Choice).
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Ne:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node(n2w 0)Ne)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Yn1 _ _ _ _ G)in Choice.
destruct(YxH _ _ _ _ _ _ _ _(reached_root _ _)Choice)as(val & z & Read & _ & Run & ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1))by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite <-Tag;destruct(memory s node);reflexivity).
pose proof(Yyq entry node 0(n2w 1)val Ne Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Run)as(x & Reject & Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YaJ2 en x(n2w 1)C K Reject)as(_ & ->).
destruct(Ya3 _ _ _ _ Rest)as(u & W & Arm).
assert(Nn:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(YgcN en u h node C Own Nz Nn W)as(Post & Mem & Loc).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nn).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrz _ _ _ _ Test)in Arm.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm)as(r & R & Ready).
pose proof(YeBS en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(Yf6 YaVb(@YNZ F)YaAH eq_refl u z None Cu Arm)as Obs.
assert(Tz:Ycw z hdr).
{ apply(Yqm u z hdr hdr Tu(N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply YcI;[discriminate|exact R]|split;[exact Tz|split]].
- apply YcI;[discriminate|]. unfold Ya;rewrite(Ybl(strlit "go")YaAH eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply YcI;[discriminate|]. unfold Ya;rewrite(Ybl(strlit "top")YaAH eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End QbvW.

Module QcTT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qch QaU QcR QaN QEl Qao.
Import Qpk Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import QpS QHt QHz QH8 QqS Qaw Qfx QGW QqX QbP Qs0.
Import QIi QEP QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ Qag Qa5 Qkn Qex QcJ.
Import QJy Qbtt QbN Qh2 QEQ QFf QbqN QcB.
Import QJN QaX Qfk.


Import Qa2.
Import QOW.
Import QamR QadM QafX QkC Qll Qcv.
Import Q28.
Import QbCb QaqJ.
Import QUO.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qam.
Import QbFI QbFJ Qat QaB.
Import QbM3 Q14 QL0 Q8n Qbk2 Qak4 QOc Qaae Qjd QTn Qxy QO8.
Import QbvW QcF.
Lemma YiQP {F}(s mid:state 64 F)h node hdr:
code s=Yi ->w2n hdr<=w2n h ->Ycw s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->
evaluate(While Yff YiH,delete_start s)=(None,mid) ->
exists r,Ya mid(strlit "res")r /\Ycw mid hdr /\eval mid YjV=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s)in *.
assert(Top:Ya entry YbF(n2w 0))by reflexivity.
assert(Node:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Yff=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(YiH,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfQ YiH eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- destruct(YiQN(dec_clock entry)u h node hdr C Own Nz Tag Node Top Low Table Row)as(r & R & Ready & Off & Stack).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;exists r;split;[exact R|split;[exact Ready|cbn[YjV Yyv eval];rewrite Stack;reflexivity]].
Qed.
Theorem YiQM {F}(s t:state 64 F)h node hdr ret:
code s=Yi ->w2n hdr<=w2n h ->Ycw s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\Ycw t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yff YiH)(Seq(While YjV Ypq)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yff YiH,delete_start s))as[[o|]u]eqn:D.
- injection E as -> _;exact(False_rect _(YfQ(While Yff YiH)eq_refl _ _ _ D)).
- destruct(YiQP s u h node hdr C Low Table Own Nz Tag Nd D)as(r & Res & Ready & Off).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(Yly u _(Var Local(strlit "res"))r ret Res E)as(-> & ->);exists r;auto.
Qed.

Theorem YiQO {F}(s t:state 64 F)h node hdr ret:code s=Yi ->w2n hdr<=w2n h ->Ycw s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->
evaluate(Y27,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\Ycw t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in *;
destruct(Ydl a b caller end_ ret ltac:(intros x y v R;destruct(YaFt _ _ _ _ _ _ _ x y _ R I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad)Tail)as(mid & Try & End)end.
destruct(YaFt _ _ _ _ _ _ _ caller mid _ Try I)as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YMb,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YiQM entry finish h node hdr rv C Low Table Own Nz Tag N Inner)as(r & -> & Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in *;destruct(YaB a b done_ last ret eq_refl End)as(u & Release & Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcyB done_ u _ Cf Release)as(Loc & Memory & Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yly u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|change(Ycw u hdr)].
apply(Yqm done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem YipE {F}(start s t:state 64 F)h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBp s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->Y03 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
w2n hdr<=w2n h ->Ycw s hdr ->evaluate(YBp,s)=(None,t) ->Ycw t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(Ya3W s h Forest)as(k & len & _ & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _);rewrite Cell in R;injection R as <-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
change(OPT_MMAP(eval s)Y26=Some vs)in Args;unfold Y26 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_ =>
cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YiQO entry z h node hdr v(YN _ _(proj1 M)_ _ Visit)Low Table Own Nz Tag N Run)as(r & -> & Ready).
exact Ready.
Qed.
End QcTT.

Module Qdjx.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QanQ QawH QauC.
Import Qa3V.

Import QLd.
Import Qafr Q9M QaX QaB QaM QQ6 QaEq Qav Qam.
Import QbfB.
Import QUO Qbec Q28 Qat6 QwB.
Import QOc Q8n QWH QO8.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\YjG(w2n hp)live kinds /\holds(Yli kinds live)(memory s) /\Ygq live root /\YuQ s(w2n hp)live kinds /\YvC s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h /\Ya s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YaKS,s)=(Some(panSem.Return ret),t) ->Y7X t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys)E.
destruct(YaZ6 s t h r ret H R E)as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(Ycnm s t(w2n h+16)(w2n hp)kinds live YaKS(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Yli kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(Yat3(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.


Import Qb8n QbCc QbFN Qb1V Qb1U QcF QaS.
Import QaRI.
Import Qpk QaqJ Qcf4 QwB Qaae Qb8i Q8n Q14 Q28.
Import QcTT QbfE QcCj.
End Qdjx.

Module Qdjy.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QaZJ QaF Qtq QbM2.
Import QcF QahQ.
Import Qat6.
Theorem Ylhc {F}(s t:state 64 F)h hp live kinds hdr p res:
YdT s h hp live kinds ->Ycw s hdr ->w2n hdr<=w2n h ->
evaluate(p,s)=(res,t) ->
(forall k,List.In k(List.map strlit["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Yva(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->
YdT t h hp live kinds /\Ycw t hdr /\
forall key len,YeN s h hp live kinds key len ->YeN t h hp live kinds key len.
Proof.
intros(out & dst & sec & Ptr & Hash & Idx & Room & Low & KLow & Above & Secure & Blocks & Graph & Paths & High)Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,Yxs s key len(w2n hp) ->Yxs t key len(w2n hp)).
{ intros key len S;apply(YaN3 s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(YaPE key len(w2n hp)a(proj1 S)Lim Byte);lia. }
assert(Header:forall n,live n ->YtN(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[Yde]in Fit;split;rewrite Yq by lia;lia. }
split.
- exists out,dst,sec;rewrite(G(strlit "heap_ptr")ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch")ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch")ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite Yq by lia;lia]|split;[exact Blocks|split]].
+ apply(Y1c(Yli kinds live)_ _ _ W);[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(Yat3(kinds n)n a ltac:(lia)Edge);lia.
+ split;[|exact(YhdK s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key & len & P & L & S & Away).
destruct(Header n In K)as(A & B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+ apply(Yqm s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+ intros key len((S & Away) & Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End Qdjy.

Module QaB9.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QaZJ QaF Qtq QbM2.
Import QcF QahQ.
Import Qat6.
Import Qa2 Qdjy QGW.
Theorem Yf0K {F} ext(s t:state 64 F)h hp live kinds hdr fp sp parent:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->
Ya s YbF parent ->push_locals s ext ->YdT s h hp live kinds ->Ycw s hdr ->w2n hdr<=w2n h ->
evaluate(Ysk ext,s)=(None,t) ->
YdT t h hp live kinds /\Ycw t hdr /\
forall key len,YeN s h hp live kinds key len ->YeN t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(YckW ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(Ylhc s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(YbD k _(Ybw k 6)_ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End QaB9.

Module QaCy.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Import Qai Qb8m QaAw QaBf QaB9.
Example ext_arm_push_route:unique_route[declaration_tail;declaration_tail;binding_tail;conditional_no]YduI ext_delete_arm(Ysk true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgLD {F}(start u:state 64 F)node:code start=Yi ->
reached QG.entry_call start(Ysk true)u ->Ya u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(Ye9 _ _ _ _ _ _ ext_arm_push_route C At)as(s & Site & Path).
destruct Path as(p & a & [= <-] & First & q & b & [= <-] & Second & r & mid & [= <-] & Bind & v & last & [= <-] & Cond & _ & <-).
assert(Cb:code b=Yi)by(exact(Ye5 _ _ _ _(Ye5 _ _ _ _(YN _ _ C _ _ Site)First)Second)).
destruct(YoS _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc & ls & rt & val & z & _ & _ & ->).
apply YbYf in Cond;[|discriminate];destruct Cond as(-> & _).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in destruct(Ye4 v(eq_sym Sh))as(w & ->);clear Sh end.
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem YiHL {F}(start u z:state 64 F)h hp live kinds hdr node:
mapped start ->Y7 u ->
reached QG.entry_call start(Ysk true)u ->Ya u(strlit "node")node ->
YdT u h hp live kinds ->Ycw u hdr ->w2n hdr<=w2n h ->
evaluate(Ysk true,u)=(None,z) ->
YdT z h hp live kinds /\Ycw z hdr /\
forall key len,YeN u h hp live kinds key len ->YeN z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & Bound & Floor & Order & _).
pose proof Pool as(out & dst & sec & Hp & _);rewrite Hp in Heap;injection Heap as <-.
destruct(YdO9 start u true M At)as(parent & Top).
exact(Yf0K true u z h hp live kinds hdr fp sp parent(YN _ _(proj1 M)_ _ At)Sp Fp ltac:(lia)Order Top(YgLD start u node(proj1 M)At N)Pool Table Low Run).
Qed.
End QaCy.

Module QbI1.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QabW QJ2 Qol QAJ.
Import QbM1 Qib QaP.
Import QbbP Qa5e Q14.
Import QbvW QaPL QL0 QcF.
Theorem YbXv {F}(s t:state 64 F)h hp live kinds hdr node:
code s=Yi ->Ya s(strlit "node")node ->YdT s h hp live kinds ->live node ->
w2n hdr<=w2n h ->Ycw s hdr ->follows_route YacC YiH s Y3H t ->
let tag:=theWord(memory s node)in
Ya t(strlit "k")tag /\Ya t(strlit "go")(n2w 0) /\
YdT t h hp live kinds /\Ycw t hdr /\
(forall key len,YeN s h hp live kinds key len ->YeN t h hp live kinds key len) /\
(forall k w,k<>strlit "go" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(YbqF s t node C N Path)as(Nz & _ & Run).
set(pre:=Yavi s tag)in *.
assert(Np:Ya pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply Y36;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(Ybgh pre t h hp live kinds node C Pool In Np Run)as(P & Loc & Key).
pose proof(YeBS pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold Ya;rewrite Loc;reflexivity|split;[unfold Ya;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold Ya;rewrite Loc;exact(YbqG s tag k w Nk Ng W).
Qed.
End QbI1.

Module QbRO.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Import QbI1 Qb8m.
Import QbN.
Theorem Yb4z {F}{origin:prog 64}(start s t:state 64 F)node:
code start=Yi ->reached origin start YiH s ->
Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(YiH,s)=(None,t) ->
exists u z,reached origin start Y3H u /\
follows_route YacC YiH s Y3H u /\evaluate(Y3H,u)=(None,z) /\
t=YcP(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(YN _ _ C _ _ Site)as Cs.
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Nd:Ya entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node(n2w 0)Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>
pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(Yn1 _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site Edge1)Edge2)as Next.
destruct(YxH _ _ _ _ _ _ _ _ Next Choice)as(val & fin & Read & Inner & Body & ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(Yyq entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in *;pose proof(dec_run(strlit "k")One _ p entry(ValWord tag)Read eq_refl)as Edge3 end.
destruct(Ya3 _ _ _ _ Body)as(x & Reject & Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(YaJ2 pre x tag Cs ltac:(reflexivity)Reject)as(_ & ->).
destruct(Ya3 _ _ _ _ Rest)as(u & W & Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity || exact Arm].
unfold YacC;cbn[follows_route].
do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End QbRO.

Module Qdjz.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Import QbI1 Qb8m.
Theorem Yksn {F}{origin:prog 64}(start row s t:state 64 F)h hp live kinds hdr node key level len top:
code start=Yi ->reached origin start Y3H s ->
follows_route YacC YiH row Y3H s ->code row=Yi ->
Ya row(strlit "node")node ->theWord(memory row node)=n2w 2 ->
Ya row(strlit "key")key ->Ya row(strlit "level")level ->Ya row(strlit "klen")len ->Ya row(strlit "top")top ->
YdT row h hp live kinds ->live node ->w2n hdr<=w2n h ->Ycw row hdr ->
evaluate(Y3H,s)=(None,t) ->
(Ya t(strlit "res")node /\YdT t h hp live kinds /\Ycw t hdr /\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/
(exists u z,reached origin start(Ysk true)u /\
YdT u h hp live kinds /\Ycw u hdr /\Ya u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\YbiM u top key level len /\evaluate(Ysk true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(YbXv row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind & Off & P & T & _ & Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _(n2w 2)(n2w 1)Kind)as G1.
pose proof(branch_guard s _(n2w 2)(n2w 2)Kind)as G2.
let q:=eval hnf in Y3H in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(Yn1 _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(Yrz _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(YiHy start s t h hp live kinds hdr node seg sl key level len top C Arm P T
(Keep(strlit "node")_ ltac:(discriminate)ltac:(discriminate)Nd)Seg Sl
(Keep(strlit "key")_ ltac:(discriminate)ltac:(discriminate)K)(Keep(strlit "level")_ ltac:(discriminate)ltac:(discriminate)Lv)
(Keep(strlit "klen")_ ltac:(discriminate)ltac:(discriminate)Len) (Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)E)as[(R & Post & Tab & Loc)|(Fit & u & z & A & Post & Tab & N & Cursor & Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)]]]].
- right;exists u,z;auto 10.
Qed.
End Qdjz.

Module QcCx.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Import QbI1 Qb8m.
Import QbRO Qdjz.
Theorem YiHA {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node key level len top:
code start=Yi ->reached origin start YiH s ->
Ya s(strlit "node")node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "top")top ->
YdT s h hp live kinds ->live node ->w2n hdr<=w2n h ->Ycw s hdr ->
evaluate(YiH,s)=(None,t) ->
(Ya t(strlit "res")node /\YdT t h hp live kinds /\Ycw t hdr /\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/
(exists u z,reached origin start(Ysk true)u /\
YdT u h hp live kinds /\Ycw u hdr /\Ya u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\YbiM u top key level len /\evaluate(Ysk true,u)=(None,z)).
Proof.
intros C At N Nz Tag K Lv Len Top Pool In Low Table E.
pose proof(YN _ _ C _ _ At)as Cs.
destruct(Yb4z start s t node C At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(Yksn start s u z h hp live kinds hdr node key level len top C Site Path Cs N Tag K Lv Len Top Pool In Low Table Run)as[(R & P & T & Off & End)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
- left;set(pre:=set_var(strlit "go")(ValWord(n2w 0))s).
split;[exact(YcI pre z(strlit "k")(strlit "res")node ltac:(discriminate)R)|].
split;[exact P|split;[exact T|split;[exact(YcI pre z(strlit "k")(strlit "go")(n2w 0)ltac:(discriminate)Off)|exact(YcI pre z(strlit "k")(strlit "top")top ltac:(discriminate)End)]]].
- destruct(YbqF s u node Cs N Path)as(_ & _ & W).
destruct(Yagg(Yavi s(theWord(memory s node)))u node Cs(YbqG s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_ & Away).
assert(Same:memory u(node+n2w 40)%w=memory s(node+n2w 40)%w).
{ apply Away;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
rewrite Same in Fit;right;exists x,y;auto 10.
Qed.
End QcCx.

Module QaAM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qch QaU QcR QaN QEl Qao.
Import Qpk Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import QpS QHt QHz QH8 QqS Qaw Qfx QGW QqX QbP Qs0.
Import QIi QEP QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ Qag Qa5 Qkn Qex QcJ.
Import QJy Qbtt QbN Qh2 QEQ QFf QbqN QcB.
Import QJN QaX Qfk.


Import Qa2.
Import QOW.
Import QamR QadM QafX QkC Qll Qcv.
Import Q28.
Import QbCb QaqJ.
Import QUO.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qam.
Import QbFI QbFJ Qat QaB.
Import QbM3 Q14 QL0 Q8n Qbk2 Qak4 QOc Qaae Qjd QTn Qxy QO8.
Import QbvW QcF.
Import QaAd QcCx.
Definition YdFS {F}{origin:prog 64}(start:state 64 F)h hp live kinds hdr node key level len:=
exists u z,reached origin start(Ysk true)u /\YdT u h hp live kinds /\
Ycw u hdr /\Ya u(strlit "node")node /\YbiM u(n2w 0)key level len /\evaluate(Ysk true,u)=(None,z).
Theorem YiHU {F}{origin:prog 64}(start s mid:state 64 F)h hp live kinds node hdr key level len:
code start=Yi ->reached origin start(While Yff YiH)(delete_start s) ->
w2n hdr<=w2n h ->Ycw s hdr ->YdT s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
evaluate(While Yff YiH,delete_start s)=(None,mid) ->
(Ya mid(strlit "res")node /\YdT mid h hp live kinds /\Ycw mid hdr /\eval mid YjV=Some(ValWord(n2w 0))) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\YdFS(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag N K Lv Len Run;set(entry:=delete_start s)in *.
assert(Top:Ya entry YbF(n2w 0))by reflexivity.
assert(Args:Ya(dec_clock entry)(strlit "node")node /\Ya(dec_clock entry)(strlit "key")key /\Ya(dec_clock entry)(strlit "level")level /\Ya(dec_clock entry)(strlit "klen")len).
{ unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Nd & Ky & Lvl & Ln).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Yff=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0)eqn:B;[discriminate Run|apply N.eqb_neq in B].
destruct(evaluate(YiH,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfQ YiH eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Go ltac:(discriminate)B))as Site.
destruct(YiHA start(dec_clock entry)u h hp live kinds hdr node key level len(n2w 0)C Site Nd Nz Tag Ky Lvl Ln Top Pool In Low Table Row)as[(R & P & T & Off & Stack)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
+ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;left;split;[exact R|split;[exact P|split;[exact T|cbn[YjV Yyv eval];rewrite Stack;reflexivity]]].
+ right;split;[exact Fit|exists x,y;auto 8].
Qed.
End QaAM.

Module QcTU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qch QaU QcR QaN QEl Qao.
Import Qpk Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import QpS QHt QHz QH8 QqS Qaw Qfx QGW QqX QbP Qs0.
Import QIi QEP QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ Qag Qa5 Qkn Qex QcJ.
Import QJy Qbtt QbN Qh2 QEQ QFf QbqN QcB.
Import QJN QaX Qfk.


Import Qa2.
Import QOW.
Import QamR QadM QafX QkC Qll Qcv.
Import Q28.
Import QbCb QaqJ.
Import QUO.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qam.
Import QbFI QbFJ Qat QaB.
Import QbM3 Q14 QL0 Q8n Qbk2 Qak4 QOc Qaae Qjd QTn Qxy QO8.
Import QbvW QcF.
Import QcCx.
Import Qwe QaAM.
Theorem YiHS {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds node hdr key level len ret:
code start=Yi ->reached origin start(Yh guestFn__mpt_delete_node_body)s ->
w2n hdr<=w2n h ->Ycw s hdr ->YdT s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\YdT t h hp live kinds /\Ycw t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\YdFS(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag Nd K Lv Len E.
do 3(let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yff YiH)(Seq(While YjV Ypq)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yff YiH,delete_start s))as[[o|]u]eqn:D.
- injection E as -> _;exact(False_rect _(YfQ(While Yff YiH)eq_refl _ _ _ D)).
- destruct(YiHU start s u h hp live kinds node hdr key level len C Visit Low Table Pool In Nz Tag Nd K Lv Len D)as[(Res & P & T & Off)|Push];[|right;exact Push].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(Yly u _(Var Local(strlit "res"))node ret Res E)as(-> & ->);left;auto.
Qed.
End QcTU.

Module QcCy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qch QaU QcR QaN QEl Qao.
Import Qpk Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import QpS QHt QHz QH8 QqS Qaw Qfx QGW QqX QbP Qs0.
Import QIi QEP QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ Qag Qa5 Qkn Qex QcJ.
Import QJy Qbtt QbN Qh2 QEQ QFf QbqN QcB.
Import QJN QaX Qfk.


Import Qa2.
Import QOW.
Import QamR QadM QafX QkC Qll Qcv.
Import Q28.
Import QbCb QaqJ.
Import QUO.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qam.
Import QbFI QbFJ Qat QaB.
Import QbM3 Q14 QL0 Q8n Qbk2 Qak4 QOc Qaae Qjd QTn Qxy QO8.
Import QbvW QcF.
Import QEE Qwe QcTU QaAM.
Lemma Yf5p {F} kind f args(s t:state 64 F):
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem YiHT {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds node hdr key level len ret:
code start=Yi ->reached origin start Y27 s ->
w2n hdr<=w2n h ->Ycw s hdr ->YdT s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
evaluate(Y27,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\path_returned_root t h node /\Ycw t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\YdFS(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros Cstart At Low Table Pool In Nz Tag Node K Lv Len E;pose proof(YN _ _ Cstart _ _ At)as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & _ & Mark & _ & Site & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v & fin & Read & _ & Next & Body & ->);injection Read as <-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in *;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;
destruct(Ydl a b caller end_ ret ltac:(intros x y v R;destruct(YaFt _ _ _ _ _ _ _ x y _ R I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad)Tail)as(mid & Try & End)end.
destruct(YaFt _ _ _ _ _ _ _ caller mid _ Try I)as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Visit:reached origin start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(Yf5p _ _ _ caller _ Try)]]]. }
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ya caller(strlit "key")key /\Ya caller(strlit "klen")len /\Ya caller(strlit "level")level).
{ unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc & Lc & Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YMb,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:Ya entry(strlit "key")key /\Ya entry(strlit "level")level /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky & Lvl & Ln).
destruct(YiHS start entry finish h hp live kinds node hdr key level len rv Cstart Visit Low Table Pool In Nz Tag N Ky Lvl Ln Inner)as[(-> & P & Ready)|Push];[|right;exact Push].
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in *;destruct(YaB a b done_ last ret eq_refl End)as(u & Release & Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcyB done_ u _ Cf Release)as(Loc & Memory & Globals).
assert(Res:Ya u(strlit "res")node)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yly u _(Var Local(strlit "res"))node ret Res Return)as(-> & ->).
left;split;[reflexivity|split].
- change(path_returned_root u h node);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom & _ & Endian & _).
assert(Own:path_returned_root done_ h node)by(apply Y36;exists hp,live,kinds;exact(conj P(or_intror In))).
unfold path_returned_root,YuQ,YvC,Yxs,Yx4,Yals,Yg7;rewrite Dom,Endian,Memory,(Globals(strlit "heap_ptr")ltac:(discriminate)),(Globals(strlit "mpt_hash_scratch")ltac:(discriminate)),(Globals(strlit "mpt_key_scratch")ltac:(discriminate));exact Own.
- change(Ycw u hdr).
apply(Yqm done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End QcCy.

Module QaCz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qch QaU QcR QaN QEl Qao.
Import Qpk Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import QpS QHt QHz QH8 QqS Qaw Qfx QGW QqX QbP Qs0.
Import QIi QEP QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ Qag Qa5 Qkn Qex QcJ.
Import QJy Qbtt QbN Qh2 QEQ QFf QbqN QcB.
Import QJN QaX Qfk.


Import Qa2.
Import QOW.
Import QamR QadM QafX QkC Qll Qcv.
Import Q28.
Import QbCb QaqJ.
Import QUO.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qam.
Import QbFI QbFJ Qat QaB.
Import QbM3 Q14 QL0 Q8n Qbk2 Qak4 QOc Qaae Qjd QTn Qxy QO8.
Import QbvW QcF.
Import QwB QcCy QaAM Qcf4.
Definition Yf9s {F}(s:state 64 F)h hdr node:=
exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\live node /\kinds node=extension_block /\YdFS(origin:=YBp)s h hp live kinds hdr node key(n2w 0)len.
Theorem YipC {F}(start s t:state 64 F)h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBp s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->Y03 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->Ycw s hdr ->evaluate(YBp,s)=(None,t) ->(path_replacement t h /\Ycw t hdr) \/Yf9s s h hdr node.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;
destruct(Ya3W s h Forest)as(key & len & Pair & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _).
rewrite Cell in R;injection R as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Pool:YdT s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached YBp s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
change(OPT_MMAP(eval s)Y26=Some vs)in Args;unfold Y26 in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ya entry(strlit "key")key /\Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky & Lv & Ln).
destruct(YiHT s entry z h hp live kinds node hdr key(n2w 0)len v(YN _ _(proj1 M)_ _ At)Visit Low Table Pool In Nz Tag N Ky Lv Ln Run)as[(-> & Ready & T)|(Fit & Push)].
- left;split;[|exact T];eapply(Yb51 _ h node);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
- assert(Kind:kinds node=extension_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
right;exists key,len,hp,live,kinds;replace(len-n2w 0)%w with len in Fit by word_ring;auto 8.
Qed.
End QaCz.

Module QaCA.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD QCF.
Import QqX QhP.
Import QYC QzW.
Import QGW Qa7.
Definition YcP0(q parent node seg len:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(YckU parent node seg len) /\a=(q+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(YckU parent node seg len) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem YfpN {F}(s t:state 64 F)fp sp parent node seg len:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Ya s YbF parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->
evaluate(Ysk true,s)=(None,t) ->exists q,
Ya t YbF q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\holds(YcP0 q parent node seg len)(memory t).
Proof.
intros C Sp Fp Range Top N S L E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,YyY in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(Yya(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=Ypx(n2w 40)sp)in *;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:Ya entry(strlit "fr")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr"=k)in Eq;congruence|exact W]. }
destruct(Yer8 entry u q parent node seg len Q(Other YbF parent ltac:(discriminate)Top) (Other(strlit "node")node ltac:(discriminate)N) (Other(strlit "seg")seg ltac:(discriminate)S) (Other(strlit "sl")len ltac:(discriminate)L)Fill)as(G & New & Par & Stores).
exists q;split;[apply YcI;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;rewrite YSp;try reflexivity;repeat constructor.
Qed.
End QaCA.

Module QaCa.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Definition Ygce {F}(u z:state 64 F) (hp node:word 64):=exists parent q sp seg sl,
Ya u YbF parent /\Ya u(strlit "seg")seg /\Ya u(strlit "sl")sl /\
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\Ya z YbF q /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q) /\w2n hp<=w2n q /\w2n q+40<=w2n sp /\
holds(YcP0 q parent node seg sl)(memory z) /\
(forall lvl,Ya u(strlit "level")lvl ->Ya z(strlit "level")(lvl+sl)%w).
Definition YezU {F}(s:state 64 F)h hdr node:=
exists key len hp live kinds u z child,
FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\
reached YBp s(Ysk true)u /\evaluate(Ysk true,u)=(None,z) /\
Ya u(strlit "node")node /\live node /\kinds node=extension_block /\
child=theWord(memory u(node+n2w 48)%w) /\Ya z(strlit "node")child /\Ygq live child /\
YdT z h hp live kinds /\Ycw z hdr /\
(forall k l,YeN u h hp live kinds k l ->YeN z h hp live kinds k l) /\Ygce u z hp node /\YbiM u(n2w 0)key(n2w 0)len.
Theorem Ylyo {F}(start s t:state 64 F)h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YBp s ->w2n hdr<=w2n h ->
evaluate(YBp,s)=(None,t) ->lower<=clock t ->Yf9s s h hdr node ->YezU s h hdr node.
Proof.
intros M B Prior Saved Site Low E End(k & l & hp & live & kinds & Pair & Fit & In & Kind & u & z & At & Pool & Table & N & Cursor & Run).
pose proof(Yn _ _ _ _ _ _ Site At)as Reach.
pose proof(YwH _ _ _ _ At)as Bound;rewrite E in Bound;cbn[snd]in Bound.
pose proof(YcNT start u(Ysk true)lower M B Prior Saved eq_refl Reach ltac:(lia))as Arenas.
destruct(YiHL start u z h hp live kinds hdr node M Arenas Reach N Pool Table Low Run)as(Post & T & Keep).
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & BoundHP & Floor & Order & _).
destruct Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);rewrite Hp in Heap;injection Heap as <-.
destruct(YdO9 start u true M Reach)as(parent & Top).
destruct(YgLD start u node(proj1 M)Reach N)as(_ & seg & sl & S & L).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Yde]in Room.
pose proof(Yeai u z node seg sl parent sp fp(YN _ _(proj1 M)_ _ Reach)Sp Fp Order Top N S L ltac:(lia)Run)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
destruct(YfpN u z fp sp parent node seg sl(YN _ _(proj1 M)_ _ Reach)Sp Fp Order Top N S L Run)as(q & TopZ & Gz & Lo & Hi & Words).
assert(Rec:Ygce u z hp node).
{ exists parent,q,sp,seg,sl;split;[exact Top|split;[exact S|split;[exact L|split;[exact Sp|split;[exact TopZ|]]]]].
split;[rewrite Gz,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Hi|split;[exact Words|]]]].
intros lvl Lev;exact(Yer9 u z lvl sl Lev L Run). }
exists k,l,hp,live,kinds,u,z,(theWord(memory u(node+n2w 48)%w)).
repeat first[assumption|reflexivity|split].
Qed.
Theorem Ylyh {F}(start s t:state 64 F)h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YBp s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->
Y03 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->Ycw s hdr ->evaluate(YBp,s)=(None,t) ->lower<=clock t ->
(path_replacement t h /\Ycw t hdr) \/YezU s h hdr node.
Proof.
intros M B Prior Saved At H R Forest Cell Nz Tag Low Table E Time.
destruct(YipC start s t h node hdr M B At H R Forest Cell Nz Tag Low Table E)as[Done|Push];[left;exact Done|].
right;exact(Ylyo start s t h hdr node lower M B Prior Saved At Low E Time Push).
Qed.
End QaCa.

Module QdjA.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import Qm2.
Import QwB QiQ QaX Qfk QaB.
Import Qat6 QoF Qat QaC.
Import QaXH Qq9.
Import Q14 QaZJ.
Import QcF QbbQ.
Theorem YiQT(track:bool) {F}(s t:state 64 F)hdr h n ptr len ret:
code s=Yi ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->
Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
w2n hdr<=w2n h ->(YmN track)s hdr ->
evaluate(YTr,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\path_returned_root t h n /\(YmN track)t hdr.
Proof.
intros C Own Nz Tag Nd P L Low Table E.
destruct(YgnO s t h n ptr len ret C Own Nz Tag Nd P L E)as(R & After).
split;[exact R|split;[exact After|]].
destruct Own as(hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _);[contradiction|].
pose proof(proj1(Graph n In))as T;rewrite Tag in T.
assert(K:kinds n=leaf_block)by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yde]in Fit.
specialize(Above n In);pose proof(w2n_lt hp)as Limit.
destruct(YdSZ s t n ptr len ret C Nd P L E)as(_ & G & Away).
apply((YabQ track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End QdjA.
