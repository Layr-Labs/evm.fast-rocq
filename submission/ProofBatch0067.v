From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0018 ProofBatch0007 ProofBatch0047 ProofBatch0054 ProofBatch0030 ProofBatch0009 ProofBatch0004 ProofBatch0019 ProofBatch0016 ProofBatch0014 ProofBatch0005 ProofBatch0055 ProofBatch0013 ProofBatch0015 ProofBatch0056 ProofBatch0023 ProofBatch0027 ProofBatch0003 ProofBatch0006 ProofBatch0036 ProofBatch0057 ProofBatch0024 ProofBatch0011 ProofBatch0037 ProofBatch0041 ProofBatch0066 ProofBatch0063 ProofBatch0012 ProofBatch0042 ProofBatch0038 ProofBatch0034 ProofBatch0043 ProofBatch0028 ProofBatch0046 ProofBatch0025 ProofBatch0026 ProofBatch0035 ProofBatch0044 ProofBatch0001 ProofBatch0029 ProofBatch0045 ProofBatch0060 ProofBatch0051 ProofBatch0039 ProofBatch0059 ProofBatch0052 ProofBatch0061 ProofBatch0053 ProofBatch0049 ProofBatch0050 ProofBatch0040 ProofBatch0058 ProofBatch0010 ProofBatch0062 ProofBatch0033 ProofBatch0020 ProofBatch0008 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.

Module Qfq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import Qb8 QsG Qp2 QbA.
Lemma Ya30 {F}(s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
Yaw s ev rec ->Yaw t ev rec.
Proof.
intros(Lo & Roof & _)Gap Gl Mem((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold YD in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold YD;rewrite Gl;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in *.
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.
Import Qgw QpG Qia.
Theorem YfVo {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yaw s ev rec ->evaluate(YOc,s)=(r,t) ->Yaf r ->
Yaw t ev rec /\YdV s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:Yaw u ev rec).
{ apply(Ya30 s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaU r)by(destruct r;exact Good ||exact Logic.I).
pose proof(YcbD YPi u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Cells.
destruct Lu as(Stack & Bank & Packet);split.
- apply(Yei z t ev rec(eq_trans End Last)).
exact(YXv YPi u z ev rec 2 r immediate_tail_checked Mu Fr Stack Bank Packet Tail Flow).
- intros addr(Watch & _);rewrite(f_equal fst(eq_trans End Last):memory t=memory z), (Cells addr Watch).
rewrite Outside;[now rewrite Mem|right];change(w2n Yy)with scratchStart in Fit.
destruct Watch as[(off & Small & ->)|HiAddr];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Import Qa0 QgZ QXb QZL QZY.
Import Qah Qcf Qaaw QFU Qav6 QE6 Qx9 Qdi Qca.
Lemma YiFi {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yaw s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->Yaw t ev rec /\YdV s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack & Bank & Packet)Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;split.
+ exact(YXv(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+ intros addr(W & _);exact(YcbD _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good addr W).
- pose proof(YXv(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(YcbD _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(YfVo u t ev rec hp nbytes r(YP _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next & After);split;[exact Next|].
intros addr W;exact(eq_trans(After addr W)(Before addr(proj1 W))).
Qed.
Theorem YfVn {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yaw s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yaw t ev rec /\YdV s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
destruct(YiFi en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next & Keep).
split;[exact(Yei u t ev rec End Next)|intros addr W;rewrite(f_equal fst End:memory t=memory u);exact(Keep addr W)].
Qed.
Theorem YiFj {F}(s t:state 64 F)ev rec hp b:
YaJl b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yaw s ev rec ->
evaluate(Yz,s)=(None,t) ->Yaw t ev rec /\YdV s t ev rec.
Proof.
intros Test Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(conj(YiFl s t ev rec _ 3 Static Fetch M Fr Gap Live Call)(YhZM s t ev rec _ 3 Static Fetch M Fr Gap Live Call)). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yaw z ev rec /\YdV s z ev rec).
{ intros z r Run Good;exact(YfVn b en z ev rec hp r(conj A B)eq_refl M Fr Low Gap Hp Hi Live Run Good). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- destruct(Transfer z _ Run eq_refl)as(Lz & Before);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ apply(Yei u t ev rec(f_equal(@Yx _)End));exact(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body).
+ intros addr Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(eq_trans(YbDN entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body addr Watch)(Before addr Watch)).
Qed.
Lemma Ycz {F}(s:state 64 F)ev rec:
Yaw s ev rec ->scratchStart<=w2n rec.
Proof.
intros((_ & _ & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Gap & _) & (b & c & top' & _ & _ & T' & Below & _) & _).
rewrite T in T';injection T' as <-;lia.
Qed.
End Qfq.

Module QXN.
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
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QdV QaB.
Import Qn4 QWF Qs5.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import QlY Qam.
Import Qcp QaM.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qei QdF.
Local Abbreviation Yda3 := (Yh guestFn_get_pre_tx_storage).
Definition Yck := match Yda3 with DecCall _ _ _ _(Seq _(Seq _ q)) => q | _ => Skip end.
Lemma YbQX {F}(s t:state 64 F)v:code s=Yi ->
evaluate(Yh guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->Yl t=Yl s.
Proof.
intros C Run;set(p:=Yh guestFn_stor_lookup)in *.
refine(YKw p s(fun st=>st=Yl s)C(fun _=>false)
(fun f=>bool_decide(f=strlit "htab_get"))_ ltac:(intros q H;discriminate H)p eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L(Yh guestFn_htab_get).
rewrite(YAJ entry finish r(YN _ _ C _ _ At)E);exact Initial.
Qed.
Theorem YbQW {F} root(start s t:state 64 F)addr val:
reached root start Yda3 s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(Yda3,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists en fin before last rv,
reached root start(Yh guestFn_record_pre_state_read)en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin /\Ya before(strlit "addr")addr /\
reached root start Yck before /\evaluate(Yck,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(YAU _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YbQX st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call Yck),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call Yck,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaB record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start(Seq record_call Yck)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start Yck before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(YcW after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End QXN.

Module Qanc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QaC QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qh3 Qjb QXN.
Definition Ya92:=Eval vm_compute in grow_preparation 18[strlit "ws_get_storage"].
Definition YdZR f:=negb(bool_decide(f=strlit "htab_set")) && existsb(fun k=>bool_decide(f=k))Ya92.
Definition Ychi:=excludes_site YF5 YdZR.
Definition Yvb:=Yh guestFn_ws_storage_trie.
Definition Yefh(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||YaE YF5 YdZR d.
Example closed_cache_call_check:forallb Yefh(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP Yi(strlit "ws_storage_trie")=Some([(strlit "root",One)],(Yvb,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YhS9 fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb Yefh fs=true ->
f<>strlit "ws_storage_trie" ->YdZR f=true ->Ychi b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold Yefh,YaE in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma YfTL {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->YdZR f=true ->Ychi b=true \/b=Yvb.
Proof.
intros C(vs & _ & L & _)A;destruct(decide(f=strlit "ws_storage_trie"))as[->|N];[right;exact(Yai _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YhS9 _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma YhSU {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->Ychi p=true ->Ychi q=true \/q=Yvb.
Proof.
intros C Step;destruct Step;unfold Ychi;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YfTL _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(YfTL _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem Yhbs {F}(start s:state 64 F):code start=Yi ->
reached Yck start(Yh guestFn_htab_set)s ->exists en,reached Yck start Yvb en /\reached Yvb en(Yh guestFn_htab_set)s.
Proof.
intros C R;assert(All:forall p u,reached Yck start p u ->Ychi p=true \/exists en,reached Yck start Yvb en /\reached Yvb en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as[Safe|(en & At & Within)].
- destruct(YhSU _ _ _ _(YN _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End Qanc.

Module QbhO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).


Definition merge_helpers:=Eval vm_compute in grow_preparation 18[strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition Ybhi f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition Ydhr:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End QbhO.

Module Q5e.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ybxx:=Op Sub[loc "n";Const(n2w 1)].
Definition Ybxz i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition YbP6:=If(Cmp NotEqual(loc "i")Ybxx)
(copy_call(Ybxz(loc "i"))(Ybxz Ybxx)(loc "esz"))Skip.
Definition Yc9A:=Store(Op Add[loc "l";Const(n2w 8)])Ybxx.
Definition Ybxy:=Seq YbP6(Seq Yc9A(panLang.Return(Const(n2w 0)))).
Lemma Yg64 {F}(s t:state 64 F)data i n width:
code s=Yi ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(YbP6,s)=(None,t) ->
locals t=locals s /\YdA s t(w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold YbP6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")Ybxx))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as <-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(Ybxz(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold Ybxz;cbn[eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply Yq;nia).
destruct(copy_call_range s t(Ybxz(loc "i")) (Ybxz Ybxx) (loc "esz")_ width C D W Small ltac:(rewrite Addr;nia)E)as(L & Writes).
split;[exact L|intros a[Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem YkGN {F}(s t:state 64 F)l data i n width ret:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(Ybxy,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(YaB YbP6 _ s t ret eq_refl E)as(u & Move & Tail).
destruct(Yg64 s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(YaB Yc9A _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u Ybxx=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold Ybxx;cbn[eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(YbE u z _ _ _ _ A V Store)as(_ & _ & Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End Q5e.

Module Q3T.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Definition Yc7j:=Cmp Equal(panLang.Load One(Ybxz(loc "i")))(loc "idx").
Definition Yad6:=Seq(If Yc7j Ybxy Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma YdRv {F}(s t:state 64 F)r:evaluate(Ybxy,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold Ybxy;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(YbP6,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(Yih YbP6 eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Yc9A,u))as[[z|]v]eqn:B.
+ intros[= <- <-];pose proof(Yih Yc9A eq_refl _ _ _ B)as E;destruct z;simpl in *;auto.
+ rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma YdRw {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(Yad6,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(Ybxy,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold Yad6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Yc7j)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(Ybxy,s))as[[res|]u]eqn:R in E;[|contradiction(YdRv _ _ _ R)].
injection E as <- <-;pose proof(YdRv _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybc _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem YkGL {F}(l data:word 64)n width a:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->
forall i(s t:state 64 F)r,i<=n ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->
Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
evaluate(While remove_guard Yad6,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Pos Small Fit Head Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(Yad6,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(YdRw(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(YkGN(dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.

Import QY Qak QcJ QPi QdB.
Lemma Yaeb {F}(s:state 64 F)l off value v:
Ya s(strlit "l")l ->Yj s l off=panSem.Word value ->
eval s(YkL(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(Yhm _ _ _ E)as(w & ->).
destruct(YJV s _ _ w E)as(p & P & Cell);unfold Ya in P;rewrite L in P;injection P as <-;congruence.
Qed.
Theorem YbDl {F}(s t:state 64 F)l data n width ret:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(Yaeb s l 8(n2w n)count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(Yaeb _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard Yad6)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard Yad6,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(YkGL l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia)C);try assumption;
unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard Yad6,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End Q3T.

Module QSp.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaY.
Theorem YiXj {F}(s t:state 64 F)l hp count width:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->
Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w count) ->
Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->
evaluate(YbgK,s)=(None,t) ->
Yj t l 0=panSem.Word hp /\Yj t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n Yy /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YbgK Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(Yb4x s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(Ya3 _ _ _ _ Tail)as(u & Copy & Stores);destruct(Ya3 _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:Ya b(strlit "np")hp /\Ya b(strlit "esz")(n2w width) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp(width*count) (proj1 Mb)Np Len ltac:(change(w2n(Yaa hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Copy)as(Loc & Keep)
end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbE u v _(Var Local(strlit "np"))_ hp(Ybc u _ l(n2w 0)Lu)Npu Put)as(_ & Base & Other).
pose proof(proj1(Ybi _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(YbE _ _ _ _ _ _(Ybc v _ l(n2w 16)Lv')Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold Yj;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yj;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcP;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybi _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QSp.

Module QSB.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Theorem Yf2d {F}(s t:state 64 F)l hp count width rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w width)%w /\Yj t l 0=panSem.Word hp /\Yj t l 8=panSem.Word(n2w(count+1)) /\Yj t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n Yy /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(YsV s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(YsV one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l /\Ya entry(strlit "n")n /\Ya entry(strlit "cap")n /\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(YiXj entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:Ya g(strlit "l")l /\Ya g(strlit "n")n /\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(YbE _ _ _ _ _ _(Ybc g _ l(n2w 8)Lg) (Ybc g _ n(n2w 1)Ng)Put)as(_ & New & Other).
pose proof(proj1(Ybi _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l /\Ya u(strlit "n")n /\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:Yj u l 0=panSem.Word hp).
{ unfold Yj;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsV u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End QSB.

Module QrJ.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition YAE {F}(s:state 64 F)l data(hp:word 64)count cap width frame:=
YfF s l data count cap /\count<=cap /\0<cap /\0<width /\w2n data+cap*width<=w2n Yy /\
forall a,cells frame a ->w2n a+8<=w2n hp /\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem YgI4 {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
YAE s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n Yy /\
forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H Limit L W((D & Nn & K) & Size & Cap & Width & Span & Apart)Run.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(Ycbj s t l data(n2w count)(n2w cap)(n2w width)rv L W D Nn K Lt Run)as(-> & New & Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply Yq;pose proof(w2n_lt Yy);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[unfold outside_bytes in *;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(Yf2d s t l hp count width rv M H Limit(proj2 Fit)L W Nn K Run)as(-> & _ & _ & _ & Room & Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply Yq;pose proof(w2n_lt Yy);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End QrJ.

Module Q94.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Definition Yhmh:=panLang.Return(Ybxz(loc "i")).
Definition YcER:=Seq(If Yc7j Yhmh Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition YRo:=While remove_guard YcER.
Lemma YfgZ {F}(s t:state 64 F)data i width r:Ya s(strlit "i")(n2w i) ->
Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->evaluate(YcER,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold YcER in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Yc7j)as[[[test]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- unfold Yhmh in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body Ybxz loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as <- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybc _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem Yhmg {F}data n width i(s t:state 64 F)rv:
i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
evaluate(YRo,s)=(Some(panSem.Return rv),t) ->
exists j,j<n /\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Le P Id Nn W E.
unfold YRo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(YcER,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(YfgZ(dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as <- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Q94.

Module Qbo9.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Definition Ybmn:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"]
(Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma YhCM {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
YAE s l data hp count cap width frame ->
evaluate(Ybmn,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n Yy /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:YAE entry l data hp count cap width frame)by exact Layout.
destruct(YgI4 entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr & -> & End & Keep).
destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:Ya writer(strlit "e")ptr)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbE writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(Ybi _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away & Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_ & _ & _ & Pos & _);unfold outside_bytes in Away;lia.
Qed.
End Qbo9.

Module Q23.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbo9 Qpi.
Theorem YcJ3 {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
YAE s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n Yy /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(YsV s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsV _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq YRo Ybmn,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data /\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l /\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YRo,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(Yhmg data count width 0 start z rv ltac:(lia)P J N Sz R)as(j & Lt & ->).
pose proof(YIJ YRo eq_refl start z _(proj1 M)R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply Yq;pose proof(w2n_lt Yy);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_ & Away & _);split;[unfold outside_bytes in *;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(YIJ YRo eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybl(strlit "l")YRo eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybl(strlit "esz")YRo eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybl(strlit "idx")YRo eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yo q hp)by(unfold Yo;rewrite G;exact H).
assert(Aq:YAE q l data hp count cap width frame)by(unfold YAE,YfF,Yj;rewrite Mem;exact Layout).
destruct(YhCM q z l data hp count cap width frame idx rv(YP _ _ _ _ R M)Hq High Lq Wq Iq Aq Final)as(ptr & V & End & Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway & E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End Q23.

Module Q3n.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaPK.
Definition YdAb:=YdU5(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition Ycpm src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition YAK p:=p=YdAb \/p=Ycpm(strlit "addr")8 20 \/p=Ycpm(strlit "key")28 32.
Lemma YKu {F}(s t:state 64 F)buf p:
YAK p ->code s=Yi ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
evaluate(p,s)=(None,t) ->locals t=locals s /\YdA s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(Ycpm src off len,s)=(None,t) ->
locals t=locals s /\YdA s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(QfZ.copy_call_range s t _(Var Local src) (Const(n2w len))_ len C(Ybc s _ _(n2w off)K)eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite A;lia)E)as(L & W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia)ltac:(lia)Run)|apply(Part _ 28 32 ltac:(lia)ltac:(lia)Run)].
assert(Fn:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(Ycai _ _ _ _ _ Fn ltac:(discriminate)YdYJ F s t(loc "kb")_ buf C K ltac:(lia)Run)as(L & W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End Q3n.

Module Qazj.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Definition YezK off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off)end.
Lemma Yi8R {F}(s:state 64 F)rec off:
Ya s(strlit "rec")rec ->eval s(YezK off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply Ybc;exact R]. Qed.
Lemma Yi8S {F}(s t:state 64 F)rec width off value a:
mapped s ->Ya s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(Store(YezK off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(Ysh s t _ _ _(w2n rec)M(Yi8R s rec off R));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma YezJ {F}(s t:state 64 F)rec src a:code s=Yi ->Ya s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply Yq;lia).
destruct(QfZ.copy_call_range s t _ src(Const(n2w 32))_ 32 C(Ybc s _ _(n2w 48)R)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite A;lia)E)as(_ & W).
apply W;left;rewrite A;lia.
Qed.
Definition YhsV:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma YezL {F}(s t:state 64 F)rec a:code s=Yi ->Ya s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(YhsV,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,YX1 in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Ya6l entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity)Fit(or_introl Old))as Sep.
exact(YgH(Yh guestFn_memzero)entry a C Sep(_,entry) (reached_root _ _)eq_refl _ _ Run).
Qed.
End Qazj.

Module QaHT.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall(vs:list(panSem.v 64))body ls rt en u val,
lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition YaV9 p:=forall(s t:state 64 F),reached root start p s ->Ya s(strlit "kb")buf ->
Ya s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.


Lemma Ycpk off value:off<width ->YaV9(Store(YezK off)value).
Proof. intros Off s t At K R E;exact(Yi8S s t rec width off value a(path_mapped _ _ _ _ M At)R Off Fit Old E). Qed.
Lemma Yi8M src:80<=width ->YaV9(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(YezJ s t rec src a(YN _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Yi8O:80<=width ->YaV9 YhsV.
Proof. intros Size s t At K R E;exact(YezL s t rec a(YN _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Yi8N args:YaV9(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(YcW s t None _ _ E)as(b & ls & rt & val & u & Entry & Run & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & A & Look & Tick);rewrite(YN _ _(proj1 M)_ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma Yf82 p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->YaV9 p ->YaV9 q ->YaV9(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(Ya3 _ _ _ _ E)as(u & A & B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite <-First;apply(Q _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybl _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybl _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Yf81 g p:YaV9 p ->YaV9(If g p Skip).
Proof.
intros P s t At K R E;destruct(YeLQ _ _ _ _ _ _ _ At E)as[(Sub & A)|(_ & SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as <-].
Qed.
Definition YdAa p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->
Ya s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma Yi8T p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->YaV9 p ->YdAa q ->YdAa(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(YaB _ _ _ _ _ Fall E)as(u & A & B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite <-First;apply(Q _ _ rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybl _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybl _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Yi8U e:YdAa(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition YdhM(p:prog 64):=match p with
|Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))))=>q
|Dec _ _ _(Seq _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q)))))))=>q
|_=>Skip end.
Definition YbsI(storage:bool):=YdhM(Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition YaWa(storage:bool):N:=if storage then 32 else 80.
End QaHT.

Module Qew.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP QaC Qah Qbd.
Import QFT QagF QaS QaL Qaa QaB Qc7 QZ QaJ.
Local Opaque guestAst Yi Ybe.
Import Qaw1 Qdy Qag Qav QaC Qkr.
Import Qqh Qah Qdv Qde Qct QQ.


Definition Ybz:=strlit "bal_key_buf".
Definition YgW:=fun f=>YnH f &&negb(bool_decide(f=strlit "bal_init")).


Example builder_key_checks:
forallb(Qah.entry_ok Ybz YgW)(functions guestAst)=true /\
keeps_key Ybz YgW(Seq Skip YkD)=true /\
YBT(Seq Skip YkD)=true /\
keeps_key Ybz YgW Ybe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaQl Qbs Qaa QfO QaX Qdv Qde.




Import Qc0 Qam.
End Qew.

Module Qvd.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition Yhh storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(YaWa storage))](YbsI storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f(vs:list(panSem.v 64))body ls rt en u val,
(index_pre_reader f \/f=strlit "htab_set") ->lookup_code Yi f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(Yhh storage)u ->
exists hp,Yo u hp /\w2n a+8<=w2n hp<=w2n Yy.
Definition Yj85 p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.










End Index.
End Qvd.

Module QbM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QaC QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qjb QXN.
Import Qanc QDf QbhO Qch QbB Qh3 QU Qaa Qbi.
Import extra.
Import Qvd QdF Qci.
Definition Yae(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition YhQV:=Eval vm_compute in grow_preparation 18[strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition YL2 f:=existsb(fun k=>bool_decide(f=k))YhQV.
Definition YeeR storage(args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=Yae storage)|_=>false end.
Definition YeNy storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>YJk f &&negb(YeeR storage args)|_=>false end.
Example builder_fill_targets storage:
forallb(YaE(YeNy storage)YL2)(functions guestAst)=true /\
excludes_site(YeNy storage)YL2(Yhh storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem Ycg8 {F}storage(s en:state 64 F):
code s=Yi ->reached(Yhh storage)s(Yh guestFn_htab_set)en ->
exists tab key value,FLOOKUP(globals en)(Yae storage)=Some(ValWord tab) /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parent).
destruct(Ygb YF5(fun _=>false)YJk Decl Parent(Yhh storage)s en(Yh guestFn_htab_set)
C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Look & Tick) & ->)]);[discriminate|].
unfold YJk in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe & Root).
pose proof(YaT _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:YeeR storage args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
cbn[YeNy YJk]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(YN _ _ C _ _ Site)in Look.
destruct(YYK _ _ _ Look)as(tab & key & value & -> & T & K & V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[YeeR]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E.
Qed.
End QbM.

Module Qni.
Import QVs.
Import QCy.
Import QaA.
Import QdE QaQ QbJ.
Import QA0 Qb4.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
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
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.

Import QW8 QMt Qjn Qa6 QKy Q9N.
Import Qkj.
Import QaQ.
Import QagH QjD QaoW QY3 Qcl QjN Q9k QeG Q2l QaI.
Import Qbq QfF Qap Qm3 Qel Qb1 QbF Qdu Qbo Qah QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qjg QbM.
Definition Yie:=Ylu++[strlit "bal_accounts";Yae false].
Definition YOW:=YaOk++Yie.




Local Opaque dispatcher evaluate Yi.


Lemma YsT {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybd s ->YD s ev ->YG ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros M Empty Ev Fr Cur Low Gap Err Run;split.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k helpers _(Ymd,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- intros a Bound;assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 M);apply(Yca s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:Yen ev rec a).
{ destruct Fr as(Lo & Top & _);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(YaPj s t ev rec err rv a(memory s a)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run))).
Qed.
End Qni.

Module QBl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import Qni QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y01)YOW=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhWL {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Ypy;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(Yczw s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YfAJ {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YBw s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Sp).
destruct(YDF s t ev sp rv Ev Sp Run)as(_ & _ & Words).
intros a Low;apply Words;exact(Ypy ev 16 a Fr ltac:(lia)ltac:(lia)).
- pose proof(YNo s t tag exn(proj1 M)Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ydme {F}(s t:state 64 F)f args p ls rt ev r:
Ydv Y5Y f=true ->mapped s ->YD s ev ->YG ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & L & _);rewrite(proj1 M)in L.
pose proof(YvH _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i Y3P ->a<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Ypy;try exact Fr;lia. }
pose proof(YAI p en ev _ _ a(proj1 M)Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en a(proj1 M)Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Definition Yg94 {F}(origin:state 64 F)ev rec(s:state 64 F):=
Ya0 s ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma YCm {F} root(start origin:state 64 F)ev rec:
mapped start ->YG ev ->forall site f args,YcE f=true ->YJ site f args ->
YcC root start(Yg94 origin ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Kx & Wx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k YOW ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))checked_stack_catalog_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Khandler:forall k,List.In k YaOk ->FLOOKUP(globals z)k=FLOOKUP(globals x)k)by(intros k I;exact(KeysZ k(in_or_app _ _ _(or_introl I)))).
split.
{ split;[unfold YD;rewrite Khandler by(cbn;auto);exact Ex|split;[rewrite Khandler by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite Khandler by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }

split;[intros k I;exact(eq_trans(KeysZ k I)(Kx k I))|].
intros a Small;rewrite <-(Wx a Small).
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ydme x z f args p ls rt ev o Slot Mx Ex Fr Enter Body a Small).
- apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YfAJ(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good a Small).
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YhWL(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good a Small).
Qed.

Theorem Ysx {F} stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
Ya0 s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
Ya0 t ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Ya0 x ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B(St & K & W);split;[exact(YhF x y ev rec Eq St)|split].
- intros key I;rewrite(f_equal snd Eq:globals y=globals x);exact(K key I).
- intros a L;rewrite(f_equal fst Eq:memory y=memory x);exact(W a L). }
refine(YtX stmt s P Transport _(Yoq stmt s P Transport YcE _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
exact(YCm stmt s s ev rec M Fr).
Qed.
End QBl.

Module QFV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd QcZ Qbq.
Import Qb8N Qeg.
Import Qcf.
Import Qni QBl.
 
Theorem YaEC {F}(s t:state 64 F)ev i j sp base(cap:word 64)rv:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->Yj s ev 8=panSem.Word base ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n i<w2n sp ->w2n j<w2n sp ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\forall a,Ylg(w2n base)(32*w2n cap)a ->memory t a=memory s a.
Proof.
intros M Fr Ev I J Height Ptr Gap Size Li Lj Run.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya7(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeC s ev k v Ev);[apply(Yca s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(Ya7(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(Ya7(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya7(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(Ya0F(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yav;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yav;try discriminate;exact I).
rewrite(YblG s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=YaeD base sp i);set(pb:=YaeD base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(Ya0F(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yav;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yav;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yav;[discriminate|exact Sh]).
rewrite(YblG s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(YaYu _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(YaYu _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcM _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(YcM _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Band:forall k:word 64,w2n k<w2n sp ->
w2n base<=w2n(YaeD base sp k) /\w2n(YaeD base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YaeD;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct(Band i Li)as(LoA & HiA);destruct(Band j Lj)as(LoB & HiB);fold pa in LoA,HiA;fold pb in LoB,HiB.
destruct(YKr _ _ s6 u None pa 32 A ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VB in H;injection H as <-;lia)WriteA)as(Gu & Ku).
destruct(Ybi _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YKr _ _ u z None pb 32 B ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VA in H;injection H as <-;lia)WriteB)as(Gz & Kz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
split;[exact(eq_trans Gz Gu)|intros a Out;change(memory z a=memory s a)].
rewrite Kz,Ku;[reflexivity|unfold Ylg in *;lia..].
Qed.
End QFV.

Module QNL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QPC Qaf1 Qcf.
Import Qni.
Section SwapInvariant.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya0 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yd9(effect_function YcE fuel)stmt=true ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YG ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma YheJ(s t:state 64 F)item sp r:
mapped s ->YG ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
P s ->evaluate(swap_call,s)=(r,t) ->YaU r ->
P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(data u(set_locals(locals s)u)eq_refl);exact(positions en u(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(data s en eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YjRd(s t:state 64 F)item r:
mapped s ->YG ev ->Ya s(strlit "item")item ->
P s ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YP _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yhv _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(YheJ x u item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(YheJ x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem Yd0G b(s t:state 64 F)r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
P s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(Ycck b Range)as L.
unfold QPC.routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(YayQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YayQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Yccm b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YcC5 b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(YjRd en u _ result M Fr A(data s en eq_refl Live)Body G)as Lu.
exact(data u t End Lu).
Qed.
End SwapInvariant.
End QNL.

Module QMD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Lemma YbzV {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yaw s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
Yaw t ev rec /\YdV s t ev rec.
Proof.
intros M Fr Gap I J Height Li Lj((Ev & R & Empty & Placed) & Bank & Record)Run.
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct Bank as(base & cap & top' & B' & C' & T & Le & Side).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Top in T;injection T as <-.
destruct(YaEC s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
assert(Flds:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Watch:forall a,Yb8l ev rec a ->memory t a=memory s a).
{ intros a[(off & Bound & ->)|Hi];apply Keep;unfold Ylg.
- rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- lia. }
split;[|intros a(W & _);exact(Watch a W)].
split.
- unfold Ya0,YD,Ybd in *;rewrite G;split;[exact Ev|split;[exact R|split;[exact Empty|]]].
exists b,sp,c,fp,top;rewrite !Flds by lia;rewrite G;auto 12.
- split;[exists b,c,top;rewrite !Flds by lia;rewrite G;auto|].
destruct Record as(child & r & A & Cur & _ & Low & _ & Valid);unfold YD in *;rewrite Ev in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
exists ev,rec;unfold YD;rewrite G;split;[exact Ev|split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall off,off<64 ->Yj t rec off=Yj s rec off)by(intros;apply Watch;left;eauto).
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Cell by lia.
Qed.

Theorem YlrM {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yaw t ev rec /\YdV s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>Yaw x ev rec /\YdV s x ev rec).
refine(Yd0G ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S & K);split;[exact(Yei x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
- intros x(S & _);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S & Words)E Good.
destruct S as(St & Bk & R);split;[exact(YXv stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
intros a A;rewrite(YcbD stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Good a(proj1 A));exact(Words a A).
- intros x y i j sp rv Mx Fx I J H Li Lj(S & W)E.
destruct(YbzV x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy & K).
exact(conj Sy(fun a A=>eq_trans(K a A)(W a A))).
- exact(conj Live(fun _ _=>eq_refl)).
Qed.

Import Qr9.
Theorem YiFn {F}(s t:state 64 F)ev rec hp b:
Y9n b=true ->eval s Yan=Some(ValWord(n2w b)) ->
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Yaw t ev rec /\YdV s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Check as[Swap|Other].
2:{ exact(YiFj s t ev rec hp b Other Fetch M Fr Low Gap Hp Hi Live Call). }
apply Bool.andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
Yaw z ev rec /\YdV s z ev rec).
{ intros z r Run Good;exact(YlrM b en z ev rec r(conj Lo Up)eq_refl M Fr Gap Live Run Good). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YbDN entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
End QMD.

Module QbSh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import Qm4 QcD4.
Lemma Yf9S {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(Yjw u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(Yhab en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height FitsI FitsJ(Yjw s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
End QbSh.

Module Qahf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Definition YaR9(key:mlstring):exp 64:=Op Add[Var Local key;panLang.Const(n2w 1)].
Definition Ybrr key:=Cmp Lower(Ya7(strlit "ev")16)(YaR9 key).
Definition YaYb(a b:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")[a;b].
Definition Ybez:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 2)])(panLang.Return(panLang.Const(n2w 0))).
Definition Ybfn key a b:prog 64:=Seq(If(Ybrr key)(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq(YaYb a b)Ybez).
Theorem Yf9x {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first:
mapped x ->YG ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
Yd0 x ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ybfn key a b,x)=(r,t) ->Yaf r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(YaR9 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[YaR9 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ybrr key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ybrr;change(match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(YaR9 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ybfn in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Yjw x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(YaYb a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Yf9S x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
* pose proof(Yf9S x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Yqa Ybez u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl(YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End Qahf.

Module QbCE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Definition YemR:exp 64:=Op And[Op Add[Var Local(strlit "x");panLang.Const(n2w 145)];panLang.Const(n2w 255)].
Lemma Yim0 {F}(s:state 64 F)w:Ya s(strlit "x")w ->
exists n,eval s YemR=Some(ValWord n) /\ w2n n<256.
Proof.
intro X;cbn[YemR eval extra.OPT_MMAP];rewrite X.
exists(word_and(w+(n2w 145+n2w 0))%w(n2w 255));split;[reflexivity|].
unfold word_and;rewrite w2n_n2w;change(w2n(n2w 255:word 64))with(N.ones 8);rewrite N.land_ones.
assert(B:w2n(w+(n2w 145+n2w 0))%w mod 2^8<256)by(apply N.mod_lt;discriminate).
rewrite N.mod_small;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma YdqQ {F}(s t:state 64 F)w v:Ya s(strlit "x")w ->
evaluate(Yh guestFn_decode_single,s)=(Some(panSem.Return v),t) ->
exists n,v=ValWord n /\w2n n<256.
Proof.
intros X Run;destruct(Yim0 s w X)as(n & Decoded & Bound).
cbn[Yh guestFn_decode_single body]in Run;fold YemR in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[p]| | ]|]in Run end;try discriminate.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Decoded in Run;injection Run as <- <-;exists n;auto.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)in Run;[destruct(_ && _)%bool in Run|];discriminate.
Qed.
End QbCE.

Module QbXa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Import Qahf QbCE Qbe Qi6.
Definition YbzW:=Ybfn(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")).
Definition Yat5:=DecCall(strlit "n")One(strlit "decode_single")[Var Local(strlit "imm")]YbzW.
Theorem YlrT {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yat5,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Yat5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YaHP s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(YdqQ en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(YbzW,?st)]=>set(x:=st)in E end.
destruct(evaluate(YbzW,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yjw last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Yf9x x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Yjw u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yjw u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QbXa.

Module QbSi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Import Qahf QbCE Qbe Qi6.
Import QbXa QbD.
Definition YaLn:=DecCall(strlit "imm")One(strlit "code_imm")[]Yat5.
Theorem YlrX {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YaLn,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold YaLn in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YaHP s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(Ye4 v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Yat5,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yat5,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yjw last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(YlrT x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval(Yjw u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yjw u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem YjRg {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaLn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Yqa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(YlrX x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YP _ _ _ _ Charge M)Fr(Yqa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QbSi.

Module QbNG.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import QT Qhj Qcf1 QZ.
Open Scope N_scope.

Definition Yfyk(e:exp 64) :=
match e with panLang.LoadByte _ => true | panLang.Const w => w2n w <? 256 | _ => false end.
Lemma YdnD {F}(s t:state 64 F)v:
evaluate(Yh guestFn_code_imm,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n w<256.
Proof.
apply(@YK8 F Yfyk(fun v=>exists w,v=ValWord w /\w2n w<256));[|reflexivity].
intros e Test st val Read;destruct e;cbn[Yfyk]in Test;try discriminate Test.
- cbn[eval]in Read;injection Read as <-;eexists;split;[reflexivity|now apply N.ltb_lt].
- eapply YdED;exact Read.
Qed.

Definition YbYD(imm:word 64):word 64 * word 64 :=
let k:=word_xor imm(n2w 143)in
let q:=word_lsr k 4 in let r:=word_and k(n2w 15)in
if w2n q <? w2n r then((q+n2w 1)%w,(r+n2w 1)%w)
else((r+n2w 1)%w,(n2w 29-q)%w).
Definition YfVh i :=
let '(a,b):=YbYD(n2w(N.of_nat i))in
(w2n a<=?16) && (w2n b<=?29).
Example exchange_positions_checked:forallb YfVh(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydum(imm:word 64):
w2n imm<256 ->let '(a,b):=YbYD imm in w2n a<=16 /\w2n b<=29.
Proof.
intro Byte;pose proof exchange_positions_checked as All.
apply forallb_forall with(x:=N.to_nat(w2n imm))in All.
- unfold YfVh in All;rewrite N2Nat.id,n2w_w2n in All.
destruct(YbYD imm);apply andb_true_iff in All as(A & B);split;now apply N.leb_le.
- apply in_seq;lia.
Qed.
End QbNG.

Module QbSj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Import Qahf QbCE Qbe Qi6.
Import Q4S.
Definition Ybrh:=Ybfn(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")).
Definition Ybrf:=DecCall(strlit "mx")One(strlit "max")[Var Local(strlit "n");Var Local(strlit "m")]Ybrh.
Theorem YiES {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ybrf,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ybrf in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YaHP s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(YcSg false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ybrh,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ybrh,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "mx")(YVb false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Ya9i false i j)as Bound;cbn iota in Bound.
match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yjw last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Yf9x x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YVb false i j)res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Yjw u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yjw u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QbSj.

Module QbXb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Import Qahf QbCE Qbe Qi6.
Import Q4S.
Import QbNG QbSj.
Definition exlocal(k:mlstring):exp 64:=Var Local k.
Definition exinc(k:mlstring):exp 64:=Op Add[exlocal k;panLang.Const(n2w 1)].
Definition exsub:exp 64:=Op Sub[panLang.Const(n2w 29);exlocal(strlit "q")].
Definition Ycmm(a b:exp 64):prog 64:=Seq(Assign Local(strlit "n")a)(Assign Local(strlit "m")b).
Definition Yavw:prog 64:=
If(Cmp Lower(exlocal(strlit "q"))(exlocal(strlit "r")))
(Ycmm(exinc(strlit "q"))(exinc(strlit "r")))
(Ycmm(exinc(strlit "r"))exsub).
Lemma Yfru {F}(s t:state 64 F)a b i j:
eval s a=Some(ValWord i) ->(forall u:state 64 F,locals u=locals s |+ (strlit "n",ValWord i) ->eval u b=Some(ValWord j)) ->
evaluate(Ycmm a b,s)=(None,t) ->
Yl t=Yl s /\Ya t(strlit "n")i /\Ya t(strlit "m")j.
Proof.
intros A B Run;unfold Ycmm in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite B in Run by reflexivity.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];injection Run as <-;repeat split;reflexivity.
Qed.
Lemma YerQ {F}(s:state 64 F)k v:Ya s k v ->eval s(exinc k)=Some(ValWord(v+n2w 1)%w).
Proof. intro V;cbn[exinc exlocal eval extra.OPT_MMAP];rewrite V;change(Some(ValWord(v+(n2w 1+n2w 0))%w)=Some(ValWord(v+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ydul {F}(s t:state 64 F)q r:
Ya s(strlit "q")q ->Ya s(strlit "r")r ->evaluate(Yavw,s)=(None,t) ->
let '(i,j):=if w2n q<?w2n r then((q+n2w 1)%w,(r+n2w 1)%w)else((r+n2w 1)%w,(n2w 29-q)%w)in
Yl t=Yl s /\Ya t(strlit "n")i /\Ya t(strlit "m")j.
Proof.
intros Q R E;unfold Yavw in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval exlocal]in E;rewrite Q,R in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n q<?w2n r).
- change(evaluate(Ycmm(exinc(strlit "q"))(exinc(strlit "r")),s)=(None,t))in E.
refine(Yfru s t _ _ _ _(YerQ s _ _ Q)_ E).
intros u Loc;apply YerQ;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact R.
- change(evaluate(Ycmm(exinc(strlit "r"))exsub,s)=(None,t))in E.
refine(Yfru s t _ _ _ _(YerQ s _ _ R)_ E).
intros u Loc;cbn[exsub exlocal eval extra.OPT_MMAP];rewrite Loc,FLOOKUP_UPDATE;change(FLOOKUP(locals s)(strlit "q")=Some(ValWord q))in Q;rewrite Q;reflexivity.
Qed.
End QbXb.

Module Qb2y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Import Qahf QbCE Qbe Qi6.
Import Q4S.
Import QbNG QbSj.
Import QbXb.
Definition Ybrg:=Seq Yavw Ybrf.
Theorem YiE0 {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ybrg,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ybrg in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yavw,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(Yqa Yavw s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live Branch Flow).
- pose proof(Ydul s x _ _ Q R Branch)as Facts.
pose proof(Ydum imm Small)as Fit;unfold YbYD in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(YiES x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first(YP _ _ _ _ Branch M)Fr I J Bi Bj(Yjw s x ev rec bs pl rows n bo arr tx log builder msg fence first E Live)Run Flow).
Qed.
End Qb2y.

Module Qb2z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Import Qahf QbCE Qbe Qi6.
Import Q4S.
Import QbNG QbSj.
Import QbXb.
Import Qb2y.
Definition exk:exp 64:=Op Xor[exlocal(strlit "imm");panLang.Const(n2w 143)].
Definition exq:exp 64:=panLang.Shift ast.Lsr(exlocal(strlit "k"))(panLang.Const(n2w 4)).
Definition exr:exp 64:=Op And[exlocal(strlit "k");panLang.Const(n2w 15)].
Definition Ybre:prog 64:=Dec(strlit "k")One exk(Dec(strlit "q")One exq(Dec(strlit "r")One exr(Dec(strlit "n")One(panLang.Const(n2w 0))(Dec(strlit "m")One(panLang.Const(n2w 0))Ybrg)))).
Lemma YafS {F}(s t:state 64 F)key e p w r:
eval s e=Some(ValWord w) ->evaluate(Dec key One e p,s)=(r,t) ->
exists u,evaluate(p,set_var key(ValWord w)s)=(r,u) /\Yl t=Yl u.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
assert(Shape:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E;cbn iota in E.
destruct(evaluate(p,set_var key(ValWord w)s))as[o u]eqn:H.
change(evaluate(p,set_locals(locals s |+ (key,ValWord w))s)=(o,u))in H;rewrite H in E;injection E as <- <-;exists u;auto.
Qed.
Theorem YiEO {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ybre,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ybre in Run;destruct(YafS _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(YafS _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(YafS _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(YafS _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4 & E4 & F4).
destruct(YafS _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Yjw t5 t ev rec bs pl rows n bo arr tx log builder msg fence first ltac:(congruence)).
exact(YiE0 s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Small eq_refl eq_refl(Yjw s s5 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)E5 Flow).
Qed.
End Qb2z.

Module QbSk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbSh Qm4.
Import Qahf QbCE Qbe Qi6.
Import QbXa QbD.
Import QbNG Qb2z.
Definition YamN:prog 64:=match Yh guestFn_op_exchange with Seq _(DecCall _ _ _ _(Seq g _))=>g|_=>panLang.Skip end.
Definition Yaq7:=Seq YamN Ybre.
Lemma YiEK {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yaq7,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live E Good;unfold Yaq7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YamN,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(Yqa YamN s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[YamN Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(YiEO s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Imm Small Live E Good).
Qed.
Definition YaG4:=DecCall(strlit "imm")One(strlit "code_imm")[]Yaq7.
Theorem YiEX {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YaG4,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold YaG4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YaHP s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(YdnD en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(Yaq7,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yaq7,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yjw last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(YiEK x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval Small(Yjw u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yd0 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yjw u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem YjQ8 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaG4,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Yqa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(YiEX x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YP _ _ _ _ Charge M)Fr(Yqa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QbSk.

Module Qdn8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Theorem Yi71 {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Ya0 s ev rec ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YOc,s)=(r,t) ->Yaf r ->
Ya0 t ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size(V & C & B & Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ya0 u ev rec).
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Ysx YPi u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as(St & Keys & Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YhF z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yy)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qdn8.

Module Qbrd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qdn8 QBl Qni Qcf Qa0 QgZ QXb QZL QZY.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YaBG n)].
Lemma push_charge_checked n:Yd9(effect_function YcE 1)(push_charge n)=true.
Proof. reflexivity. Qed.
Lemma YkkT {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Ya0 s ev rec ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->
Ya0 t ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size Live Hp Hi Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;destruct(Ysx _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good)as(S & K & W).
split;[exact S|split;[exact K|intros a Small;apply W;change(w2n Yy)with scratchStart in Hi;lia]].
- destruct(Ysx _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as(S & K & W).
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(H:Yo u hp)by(unfold Yo;rewrite K by(apply in_or_app;right;now left);exact Hp).
destruct(Yi71 u t ev rec nbytes hp r(YP _ _ _ _ E M)Fr A Size S H Hi Run Good)as(T & J & Y).
split;[exact T|split;[intros k I;exact(eq_trans(J k I)(K k I))|intros a Fit;rewrite(Y a Fit);apply W;change(w2n Yy)with scratchStart in Hi;lia]].
Qed.
Theorem YgID {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
Ya0 s ev rec ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Ya0 t ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range O M Fr Live Hp Hi Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
destruct(YkkT en u ev rec _ hp result M Fr A Size Live Hp Hi Body G)as(S & K & W).
split;[exact(YhF u t ev rec End S)|split].
- intros k I;rewrite(f_equal(fun x=>FLOOKUP(snd x)k)End:FLOOKUP(globals t)k=FLOOKUP(globals u)k);exact(K k I).
- intros a Fit;rewrite(f_equal(fun x=>fst x a)End:memory t a=memory u a);exact(W a Fit).
Qed.
End Qbrd.

Module QyP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qi6 QdX Qcf Qac Qag QQ QG Qbe Qaf QT QN Qap QZ QY QbF QaE QdS Qbr QaV Qer QeL Qd6 Qca QU Qam QJ Qrd Qahf QbSi QbXa QbSk QbSj Qb2z Qb2y QbXb QbNG QbCE Q4S QGN Qbp QfD QaK QE6 Qafd Qdw Qak Qh9 QaC QcZ Qao QFP.
Import QbD Qbrd Qbq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section ExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya0 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ybez;Yavw;YamN] ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YG ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(YaYb a b,x)=(r,u) ->YaU r ->P u.
Local Lemma Same(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)). Qed.
Theorem Yf4X(x t:state 64 F)key a b i j mx r:
mapped x ->YG ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
P x ->evaluate(Ybfn key a b,x)=(r,t) ->Yaf r ->
P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(YaR9 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[YaR9 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ybrr key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ybrr;change(match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(YaR9 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ybfn in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Same x(empty_locals x)eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(YaYb a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
* pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ybez u t r(or_introl eq_refl) (YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.

Theorem YlrV(s t:state 64 F)imm r:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->P s ->
evaluate(Yat5,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Yat5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(YdqQ en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(YbzW,?st)]=>set(x:=st)in E end.
destruct(evaluate(YbzW,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(Yf4X x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem YheT(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(YaLn,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold YaLn in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(Ye4 v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Yat5,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yat5,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(YlrV x last imm res Mu Fr Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.



Theorem YiEU(s t:state 64 F)i j r:
mapped s ->YG ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->
evaluate(Ybrf,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ybrf in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(YcSg false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ybrh,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ybrh,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "mx")(YVb false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Ya9i false i j)as Bound;cbn iota in Bound.
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(Yf4X x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YVb false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem YiE2(s t:state 64 F)imm r:
mapped s ->YG ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->
P s ->
evaluate(Ybrg,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ybrg in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yavw,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(Checked Yavw s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ydul s x _ _ Q R Branch)as Facts.
pose proof(Ydum imm Small)as Fit;unfold YbYD in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(YiEU x t _ _ r(YP _ _ _ _ Branch M)Fr I J Bi Bj(Same s x E Live)Run Flow).
Qed.

Theorem YiEQ(s t:state 64 F)imm r:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(Ybre,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ybre in Run;destruct(YafS _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(YafS _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(YafS _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(YafS _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4 & E4 & F4).
destruct(YafS _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same t5 t ltac:(congruence)).
exact(YiE2 s5 t5 imm r M Fr Small eq_refl eq_refl(Same s s5 eq_refl Live)E5 Flow).
Qed.

Lemma YiEM(s t:state 64 F)imm r:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(Yaq7,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Yaq7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YamN,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(Checked YamN s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[YamN Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(YiEQ s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem YfVi(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(YaG4,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold YaG4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(YdnD en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(Yaq7,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yaq7,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(YiEM x last imm res Mu Fr Nval Small(Same u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.


End ExtendedSwaps.

Section ChargedExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya0 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yd9(effect_function YcE fuel)stmt=true ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YG ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(YaYb a b,x)=(r,u) ->YaU r ->P u.
Local Lemma YfCJ stmt s t r:In stmt[Ybez;Yavw;YamN] ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem YcZC(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaLn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(YheT ev rec P Stack Data YfCJ Positions x t r(YP _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem YcZB(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaG4,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfVi ev rec P Stack Data YfCJ Positions x t r(YP _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwaps.
End QyP.

Module QUY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd QcZ Qbq.
Import Qb8N Qeg.
Import Qcf.
Import Qni QBl.
Definition YOH {F}(origin s:state 64 F)ev rec:=
Ya0 s ev rec /\
(forall k,List.In k YOW ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Yaps {F}(origin s t:state 64 F)ev rec:
Yx t=Yx s ->YOH origin s ev rec ->YOH origin t ev rec.
Proof.
intros E(S & K & W);split;[exact(YhF s t ev rec E S)|split].
- intros k In;rewrite(f_equal snd E:globals t=globals s);exact(K k In).
- intros a B;rewrite(f_equal fst E:memory t=memory s);exact(W a B).
Qed.


Import QFV.
Lemma YheQ {F}(origin s t:state 64 F)ev rec i j sp rv:
mapped s ->YG ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YOH origin s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
YOH origin t ev rec.
Proof.
intros M Fr I J Height Li Lj((Ev & R & Empty & St) & Keys & Words)Run.
destruct St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
destruct(YaEC s t ev i j sp base cap rv M Fr Ev I J Height Ptr Gap Size Li Lj Run)as(G & Keep).
assert(Fields:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[unfold YD in *;now rewrite G|split;[now rewrite G|split;[unfold Ybd in *;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Fields by lia;rewrite G;auto 9.
- split;[intros k In;rewrite G;exact(Keys k In)|].
intros a A;rewrite Keep;[exact(Words a A)|left;lia].
Qed.
End QUY.

Module QauE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QPC Qaf1 Qcf.
Import QBl QUY Qni.
Lemma Yfcm {F}(origin:state 64 F)stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
YOH origin s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
YOH origin t ev rec.
Proof.
intros Static M Fr(St & K & W)Run Flow.
destruct(Ysx stmt s t ev rec fuel r Static M Fr St Run Flow)as(St' & K' & W').
exact(conj St'(conj(fun k H=>eq_trans(K' k H)(K k H))(fun a H=>eq_trans(W' a H)(W a H)))).
Qed.
Import QNL.




Theorem YlrL {F} b(origin s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
YOH origin s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YOH origin t ev rec.
Proof. exact(Yd0G ev rec(fun x=>YOH origin x ev rec)
(fun x y=>Yaps origin x y ev rec)(fun _ H=>proj1 H)
(fun stmt x y=>Yfcm origin stmt x y ev rec)
(fun x y=>YheQ origin x y ev rec)b s t r). Qed.
End QauE.

Module QLs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import Qcf Qni.
Import QUY QauE QPC.
Definition YbVC {F}(origin s:state 64 F)ev rec lo:=
Ya0 s ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Ydl9 {F}(origin s t:state 64 F)ev rec lo:
Yx t=Yx s ->YbVC origin s ev rec lo ->YbVC origin t ev rec lo.
Proof.
intros D(St & K & W);split;[exact(YhF s t ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals t=globals s);exact(K k In).
- intros a Above Below;rewrite(f_equal fst D:memory t=memory s);exact(W a Above Below).
Qed.
Theorem YcOG {F}(s t:state 64 F)ev rec op lo:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->
YbVC s z ev rec lo) ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
Theorem YcOF {F}(s t:state 64 F)ev rec op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->
YOH s z ev rec) ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Pass Run.
destruct(YcOG s t ev rec op 0 Fetch M Fr Low Gap St
(fun z r E G=>let h:=Pass z r E G in conj(proj1 h)(conj(proj1(proj2 h))(fun a _=>proj2(proj2 h)a)))Run)
as(Seen & Keys & W).
exact(conj Seen(conj Keys(fun a=>W a(N.le_0_l _)))).
Qed.

Theorem YlrI {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St.
apply(YcOF s t ev rec(n2w b)Fetch M Fr Low Gap St).
intros z r Run Good;exact(YlrL b s(YaY s(n2w b))z ev rec r Range
eq_refl M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
Qed.
End QLs.

Module Qchn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Lemma YhWH {F}(origin s t:state 64 F)ev rec a e r:
YG ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
YOH origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
YOH origin t ev rec.
Proof.
intros Fr A Width((V & C & B & Stack) & Keys & Words)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YKr a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold Yj in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
split;[intros k In;rewrite Gl;exact(Keys k In)|].
intros a0 Below;rewrite Keep;[exact(Words a0 Below)|left;rewrite Off by lia;lia].
Qed.
Import QV7 Qbe.
Section Regions.
Context {F:Type}(root:prog 64)(start origin:state 64 F)(ev rec:word 64).
Local Abbreviation P:=(fun x=>YOH origin x ev rec).
Lemma YhZv(leaf:prog 64->bool)fuel:
mapped start ->YG ev ->
(forall p,leaf p=true ->YdX root start P p) ->
forall p,YeM(fun q=>leaf q ||Yd9(effect_function YcE fuel)q)
(YDL(effect_function YcE fuel))p=true ->YdX root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Yaps origin x y ev rec E)).
refine(YaHn root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(Yfcm origin q x t ev rec fuel r Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+ exact(Yoq root start P T YcE(YCm root start origin ev rec M Fr)M fuel site f args Write Here).
Qed.
End Regions.
Theorem YjlO {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->YG ev ->YOH origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->YaU r ->YOH origin t ev rec.
Proof.
intros M Fr L Run Flow.
refine(YhZv _ s origin ev rec jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YhWH origin x y ev rec _ _ res Fr(Ydy x _ ev 0 Ev)_ Live E).
exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qchn.

Module Qsg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QG QaV Qag.
Import Qchn Q2A QUY QLs Qcf Qni QgZ.
Lemma Yx6 {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->
(forall x y,Yx y=Yx x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros(cost & Route)Look Op M Move Body Run Flow.
destruct(YkK _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold YkV in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Move u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Move u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.

Local Transparent dispatcher Yi.
Definition YED(conditional:bool):N:=if conditional then 87 else 86.
Definition YeC3(conditional:bool):=if conditional then strlit "op_jumpi" else strlit "op_jump".
Lemma Yb10 conditional:
(exists cost,YfR(n2w(YED conditional))dispatcher=Some(cost,Some(YkV(YeC3 conditional)))) /\
lookup_code Yi(YeC3 conditional) (@nil(panSem.v 64))=Some(jump_body conditional,(FEMPTY,One)).
Proof.
destruct conditional;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP Yi ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YjlT {F} conditional(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w(YED conditional))) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(YcOF s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaY s(n2w(YED conditional)))in *.
destruct(Yb10 conditional)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>YOH s x ev rec)r Route Look eq_refl M
(fun x y=>Yaps s x y ev rec));[|exact Run|exact Good].
intros t' out Body Flow;apply(YjlO conditional s(set_locals FEMPTY(dec_clock en))t' ev rec out
M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qsg.

Module Qb9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Qm4.
Lemma YcZl {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->
Yd0 z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(cost & Route)Look Op M Live Body Run Flow.
destruct(YkK _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold YkV in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Yjw u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Yjw u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qb9e.

Module QHr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Lemma YeL0 {F}(s t:state 64 F)op f p r(P:state 64 F->Prop):
(forall x y,Yl y=Yl x ->P x ->P y) ->
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->
(forall z out,clock s<>0 ->evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Frame(cost & Route)Look Op M Body Run Flow.
destruct(YkK _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold YkV in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Flow)].
Qed.
End QHr.

Module QBL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Parameters.
Import QyP Qahf QLs QauE QUY Qsg Qni Qah Qbp QaK Qac Qbr Qcf Qaf QQ QY QT QN Qap QZ Qj6 Qpp QaV QG Qrd Qa1 QU QaE QaC Qak Qd6 Qb9e QHr.
Import QgZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Lemma YkbY {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->YG ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YOH origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
YOH origin t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(Yaps origin u(set_locals(locals s)u)ev rec eq_refl);exact(YheQ origin en u ev rec i j sp _ M Fr eq_refl eq_refl Height FitsI FitsJ(Yaps origin s en ev rec eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Local Transparent dispatcher Yi.
Definition YJL(exchange:bool):N:=if exchange then 232 else 231.
Definition Yeso(exchange:bool):=if exchange then strlit "op_exchange" else strlit "op_swapn".
Definition YfWE(exchange:bool):=if exchange then Yh guestFn_op_exchange else Yh guestFn_op_swapn.
Lemma YaVl exchange:
(exists cost,YfR(n2w(YJL exchange))dispatcher=Some(cost,Some(YkV(Yeso exchange)))) /\
lookup_code Yi(Yeso exchange) (@nil(panSem.v 64))=Some(YfWE exchange,(FEMPTY,One)).
Proof.
destruct exchange;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP Yi ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YiHo {F} exchange(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w(YJL exchange))) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(YcOF s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaY s(n2w(YJL exchange)))in *.
destruct(YaVl exchange)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>YOH s x ev rec)r Route Look eq_refl M
(fun x y=>Yaps s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow.
set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(Live:YOH s entry ev rec)by(exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
destruct exchange;
[refine(YcZB ev rec(fun x=>YOH s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)|
refine(YcZC ev rec(fun x=>YOH s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)];
first[exact(fun x(h:YOH s x ev rec)=>proj1 h)
|exact(fun x y=>Yaps s x y ev rec)
|exact(fun stmt x y=>Yfcm s stmt x y ev rec)
|exact(fun x y=>YkbY s x y ev rec)].
Qed.
End QBL.

Module Qjf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qsg Qj6 Qpp QHr Qr9.
Definition Ydo {F}(origin x:state 64 F)ev rec:=Yaw x ev rec /\YdV origin x ev rec.
Lemma YqN {F}(origin x y:state 64 F)ev rec:
Yx y=Yx x ->Ydo origin x ev rec ->Ydo origin y ev rec.
Proof.
intros D(S & K);split;[exact(Yei x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
Qed.
Lemma YiFk {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->YG ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Ydo origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
Ydo origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(YqN origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L & W).
destruct(YbzV en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(fun a A=>eq_trans(K a A)(W a A))).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.


Theorem YfVm {F} exchange(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w(YJL exchange))) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Yaw t ev rec /\YdV s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YJL exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ydo s z ev rec).
{ intros z r Run Good;destruct(YaVl exchange)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>Ydo s x ev rec)r Route Look eq_refl M
(fun x y=>YqN s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:Ydo s entry ev rec)by(exact(conj Live(fun _ _=>eq_refl))).
destruct exchange;
[refine(YcZB ev rec(fun x=>Ydo s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|
refine(YcZC ev rec(fun x=>Ydo s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];
first[exact(fun x(w:Ydo s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>YqN s x y ev rec)
|exact(fun x y a b i j sp r=>YiFk s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St & Bk & R) & W)E Fw;split;
[exact(YXv stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:intros a A;rewrite(YcbD stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Fw a(proj1 A));exact(W a A). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YJL exchange))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YbDN entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.

Definition Ypr b:=(b=?231)||(b=?232)||Y9n b.
Theorem YaVk {F}(s t:state 64 F)ev rec hp b:
Ypr b=true ->eval s Yan=Some(ValWord(n2w b)) ->
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Yaw t ev rec /\YdV s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(YfVm false s t ev rec Fetch M Fr Gap Live Run).
+ exact(YfVm true s t ev rec Fetch M Fr Gap Live Run).
- exact(YiFn s t ev rec hp b Old Fetch M Fr Low Gap Hp Hi Live Run).
Qed.
End Qjf.

Module QaiN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Theorem YfGI {F}(origin s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
Ydo origin s ev rec ->Ydo origin t ev rec.
Proof.
intros Fr Gap G Keep(((V & Cur & Empty & Stack) & Bank & Rc) & Old).
destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold YD in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(Fields:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(R:forall i,i<64 ->Yj t rec i=Yj s rec i)by(intros;apply Keep;rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold Ya0,YD,Ybd in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold YD;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i & I & ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma Yfyd {F}(origin s t:state 64 F)ev rec(dst:word 64)addr rhs:
YG ev ->w2n rec+104<=w2n ev ->Ydo origin s ev rec ->Yab s ev ->
eval s addr=Some(ValWord dst) ->
w2n dst<w2n rec ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
Ydo origin t ev rec /\Yab t ev /\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Below Run.
destruct(YDQ addr rhs s t dst(w2n dst)1 At ltac:(lia)Run)as(_ & G & W).
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros;apply High;rewrite Yq;[lia|];destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[exact(YfGI origin s t ev rec Fr Gap G High Live)|split].
- apply(Yio s t ev);[now rewrite G|intros i I;apply Field;unfold Ymm in I;lia|exact Buf].
- unfold spendable,Qbh.Ybh;rewrite !Field by lia;reflexivity.
Qed.
Lemma YlR1 {F}(origin s:state 64 F)ev rec off:
Ydo origin s ev rec ->Yab s ev ->
dimword 64<=w2n(Y8(memory s)ev 24)+w2n off ->
w2n(Y8(memory s)ev 24+off)%w<w2n rec.
Proof.
intros Live(fp & Fp & Floor & Length & Fit)High.
destruct Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
set(mem:=Y8(memory s)ev 24)in *;pose proof(w2n_lt mem);pose proof(w2n_lt off).
unfold word_add;rewrite w2n_n2w.
replace(w2n mem+w2n off)with((w2n mem+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.




Lemma YhPZ {F}(origin s t:state 64 F)ev rec offset addr rhs:
YG ev ->w2n rec+104<=w2n ev ->Ydo origin s ev rec ->Yab s ev ->
eval s addr=Some(ValWord(Y8(memory s)ev 24+offset)%w) ->
w2n offset<w2n(Y8(memory s)ev 32) ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
Ydo origin t ev rec /\Yab t ev /\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Off Run.
pose proof Buf as(fp & Fp & Floor & Length & Fit).
pose proof Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
set(mem:=Y8(memory s)ev 24)in *;set(len:=Y8(memory s)ev 32)in *.
assert(Sum:w2n(mem+offset)%w=w2n mem+w2n offset)by(rewrite <-(n2w_w2n offset)at 1;apply Yq;pose proof(w2n_lt top);lia).
eapply(Yfyd origin s t ev rec(mem+offset)%w addr rhs Fr Gap Live Buf At);[rewrite Sum;lia|exact Run].
Qed.
End QaiN.

Module QcrP.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import QaE Qne QbP QVC QbL Qbo.
Import Q35 Qeg QdN QdX.
Theorem Yjtu {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
YG ev ->Y7 t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr(h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _)Keys D Byte(Heap & High) ((Ev & Cur & Empty & Stack) & G).
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
split.
- split;[unfold YD;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & height & cap & old & sp & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as <-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
- apply(Yx2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);try assumption.
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros off I;apply Field;cbn;intuition congruence.
Qed.
End QcrP.

Module QaOz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Q29 Q35 QcrP QaE QZ.
Lemma YfEw {F}(s t:state 64 F)dst len base size newlen rv ev:
mapped s ->YG ev ->YD s ev ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->
evaluate(Ybey dst len,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev D N Low High New Run.
destruct(YaB(YEx dst len)_ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(YaB(panLang.Store(Yfl(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v & Store & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YNX s u dst len base size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Clear)as(Loc & G & W).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in *;now rewrite Loc).
assert(Eu:YD u ev)by(unfold YD;now rewrite G).
destruct(YbE u v _ _ _ _(Ydy u _ ev 32 Eu)V Store)as(_ & _ & Keep).
assert(Final:memory t=memory v)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity).
split.
- intros x X;rewrite Final,Keep;[apply W;left;lia|intro Eq;subst x;rewrite Yq in X by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia].
- intros x X N32 N40;rewrite Final,Keep by exact N32;apply W;right;lia.
Qed.
Theorem Yd5D {F}(s t:state 64 F)ev
(base len cap size:N)rv:
mapped s ->YG ev ->YD s ev ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YahL in B3 by(rewrite YTj by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC entry ev 24 _ Ev(Yca s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yf3 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(YfEw entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev M Fr Ev A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3)as Pu.
exact Pu.
Qed.
End QaOz.

Module QaNR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Qbo5 Q29 QaY Qne QgR QapV QLI.
Import QbtK Qbwa QaOz QaE QZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Import Qbo5 Q29 QaY Qne QgR QZ QapV QLI.
Import QbtK QaC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Import Q29 Qbwa QaE.
Lemma YgTF {F}(s t:state 64 F)ev
(fp sp base cap nc:word 64):
mapped s ->YG ev ->YD s ev ->Y7 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
expansion_memory s t ev /\YD t ev /\locals t=locals s /\Yj t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(Ya3 _ _ _ _ Run)as(u & Alloc & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & Clear & Store).
destruct(Ycy1 s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YP _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yf3 24)=Some(ValWord base)).
{ apply(YeC u ev);[exact Ev|apply(Yca u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YNX u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv & Gv & W).
pose proof(proj1(Ybi _ _ _ _ Store))as Lt;pose proof(proj2(Ybi _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfl(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydy;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbE _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:Y7 t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold YaL;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[split|split;[unfold YD;now rewrite Gt,Gv|split;[congruence|split;[|lia]]]].
- intros a H;rewrite Wt by(apply Ypy;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu.
- intros a H _ Dif;exact(High a H Dif).
- unfold Yj;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa7.Ydg ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
Theorem YewJ {F}(s t:state 64 F)ev
(fp sp base cap newlen:word 64):
mapped s ->YG ev ->YD s ev ->Y7 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
expansion_memory s t ev /\YD t ev /\Yj t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yav;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply Yav;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:Y7 after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(YgTF after u ev fp sp base cap nc
Ma Fr ltac:(unfold YD;rewrite Gl;exact Active)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(Pu & ActiveU & Lu & Bu & Room).
split;[|split;[exact ActiveU|]].
{ change(expansion_memory s u ev);unfold expansion_memory in *;rewrite <-(f_equal fst Same:memory after=memory s);exact Pu. }
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcI;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
Theorem YdxP {F}(s t:state 64 F)ev
(base len cap size:N)(fp sp:word 64)rv:
mapped s ->YG ev ->YD s ev ->Y7 s ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaB(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(YewJ entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(Pm & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC mid ev 24 _ ActiveM(Yca mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(YfEw mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail)as Pu.
change(expansion_memory entry u3 ev);destruct Pm as(Lo & Hi),Pu as(Lo' & Hi');split.
- intros x X;rewrite Lo' by exact X;exact(Lo x X).
- intros x X N32 N40;rewrite Hi' by assumption;exact(Hi x X N32 N40).
Qed.
End QaNR.

Module QcWO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Import Qbo5 QaY Qne QgR QZ QapV QLI.
Import Qcrd Qae.
Import QbtK QaC.

Import QbA QY.
Import Q29 Qbwa.
Import QcgZ QbQ.
Import Qb2h Qcg0 Qcre Qcrf QaE QaNR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YkJI {F}(s t:state 64 F)ev
(fp sp base cap nc:word 64):
mapped s ->YG ev ->YD s ev ->Y7 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
Yb82 t ev base nc.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
pose proof(YgTF s t ev fp sp base cap nc M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run)as(_ & _ & _ & Bt & _).
destruct(Ya3 _ _ _ _ Run)as(u & Alloc & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & Clear & Store).
destruct(Ycy1 s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Ev0).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YP _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yf3 24)=Some(ValWord base)).
{ apply(YeC u ev);[exact Ev|apply(Yca u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YNX u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv & Gv & W).
pose proof(proj1(Ybi _ _ _ _ Store))as Lt;pose proof(proj2(Ybi _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfl(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydy;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(YgTH s u _ fp sp(nc-cap)%w(proj1 M)SP Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Gp & FitQ).
exists nc,(Yaa fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(YbE _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.

Theorem Yh1N {F}(s t:state 64 F)ev
(fp sp base cap newlen:word 64):
mapped s ->YG ev ->YD s ev ->Y7 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
Yb82 t ev base newlen.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yav;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply Yav;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:Y7 after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(YkJI after u ev fp sp base cap nc
Ma Fr ltac:(unfold YD;rewrite Gl;exact Ev0)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(c & f & Bc & Cc & PtrFinal & Low & Le & Fits).
exists c,f;repeat split;try assumption;lia.
Qed.

Theorem Yhqj {F}(s t:state 64 F)ev
(base len cap size:N)rv:
mapped s ->YG ev ->YD s ev ->Y7 s ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
Yab s ev ->Yab t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Floor Enough Limit Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YahL in B3 by(rewrite YTj by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC entry ev 24 _ Ev(Yca s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yf3 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }

assert(R:Yb82 entry ev(n2w base) (n2w(len+size))).
{ destruct Buf as(f & Fp & _ & _ & EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold Y8 in EndCap;unfold Yj in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap |- * by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(Yab u3 ev);exact(Yduv entry u3 clear_address expand_quantity(n2w(base+len))size(n2w base)(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New R B3).
Qed.

Theorem Yf4i {F}(s t:state 64 F)ev
(base len cap size:N)(fp sp:word 64)rv:
mapped s ->YG ev ->YD s ev ->Y7 s ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
Yab s ev ->Yab t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaB(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(YewJ entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(_ & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC mid ev 24 _ ActiveM(Yca mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Yh1N entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as Reservation.
change(Yab u3 ev).
exact(Yduv mid u3 clear_address expand_quantity(n2w(base+len))size(n2w base) (n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Reservation Tail).
Qed.
End QcWO.

Module QaQr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QQ QZ Qap QaE Qaw QbQ QN QT QaX QU Qet QcWO QhS QY QcK QbA Qag Qac QhY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YhsU {F}(s t:state 64 F)r:
Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(r,t) ->
Yl t=Yl s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;reflexivity.
Qed.
Theorem Ydkt {F}(v out:state 64 F)ev amount rv fp sp:
mapped v ->YG ev ->YD v ev ->Y7 v ->
FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->Yab v ev ->
Ya v(strlit "expand_by")amount ->w2n amount<274877906944 ->
evaluate(YcX,v)=(Some(panSem.Return rv),out) ->Yab out ev.
Proof.
intros Mv Ev Active Arena Fp Sp Ord Below Buf Sz Small Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(Yej v out ev);[|exact Buf].
pose proof(YhsU v out _ Sz Expand)as E;change(Yx(Yl out)=Yx(Yl v));now rewrite E.
- pose proof Buf as(f & Fp' & Floor & Length & Cap);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Y8(memory v)ev 24)in *;set(len:=Y8(memory v)ev 32)in *;set(cap:=Y8(memory v)ev 40)in *.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybo).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybo).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybo).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
+ exact(Yhqj v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia)Expand Buf).
+ exact(Yf4i v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Buf).
Qed.
End QaQr.

Module QcrQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Import Qbo5 QaY Qne QgR QZ QapV QLI.
Import Qcrd Qae.
Import QbtK QaC.

Import QbA QY.
Import Q29 Qbwa.
Import QcgZ QbQ.
Import Qb2h Qcg0 Qcre Qcrf QaE QaNR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaQr Qab QJ Qaa Qac Qa2 Qah QaP.
Lemma expansion_result_length {F}(s t:state 64 F)ev(len size:N)rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 32=Word(n2w len) ->
Ya s(strlit "expand_by")(n2w size) ->evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
Yj t ev 32=Word(n2w(len+size)).
Proof.
intros M Fr Ev Len Size Run.
destruct(classic(n2w size=(n2w 0:word 64)))as[Zero|NZ].
{ rewrite Zero in Size;pose proof(YhsU s t _ Size Run)as Eq.
change(Yj(Yl t)ev 32=Word(n2w(len+size)));rewrite Eq,<-word_add_n2w,Zero,(proj1 WORD_ADD_0);exact Len. }
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.

destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
unfold capacity_body in B3.
destruct(YaB(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid & Grow & Tail).
destruct(YaB(YEx clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(u & Clear & Rest).
destruct(YaB(panLang.Store(Yfl(strlit "ev")32)(Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v & Store & End).
assert(Em:YD mid ev).
{ assert(K:FLOOKUP(globals mid)(strlit "ev")=FLOOKUP(globals entry)(strlit "ev")).
{ refine(YbD(strlit "ev")_(Ybw _ 5) (If expansion_cond growth_arm panLang.Skip)_ entry mid None(proj1 M)Grow);vm_compute;reflexivity. }
unfold YD;rewrite K;exact Ev. }
assert(Mm:mapped mid)by exact(YP _ entry _ _ Grow M).
assert(Eu:YD u ev).
{ assert(K:FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals mid)(strlit "ev")).
{ refine(YbD(strlit "ev")_(Ybw _ 5) (YEx clear_address expand_quantity)_ mid u None(proj1 Mm)Clear);vm_compute;reflexivity. }
unfold YD;rewrite K;exact Em. }
assert(Lm:Ya mid(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybl(strlit "nlen") (If expansion_cond growth_arm panLang.Skip)eq_refl entry mid None Grow Logic.I);exact New. }
assert(Lu:Ya u(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybl(strlit "nlen") (YEx clear_address expand_quantity)eq_refl mid u None Clear Logic.I);exact Lm. }
destruct(QaF.YbE u v _(Var Local(strlit "nlen"))_ _(Ydy u _ ev 32 Eu)Lu Store)as(_ & Val & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-.
all: exact Val.
Qed.
End QcrQ.

Module QcWP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import Qa34.
Import QqL.
 
Lemma YhXY {F}(s t:state 64 F)x z:
code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>Yjz ->w2n x<=w2n z /\w2n z mod 32=0 /\(w2n x mod 32=0 ->z=x).
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[exact Z|reflexivity]].
- destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply Yuw in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(Y8g en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w & Eq & Exact)end.
injection Eq as <-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod(w2n x)32 ltac:(discriminate))as Parts;fold r in Parts.
assert(Rnz:r<>0).
{ intro R0;assert(T:bool_decide((n2w r:word 64)=n2w 0)=true)by(apply bool_decide_spec;rewrite R0;reflexivity);congruence. }
split;[lia|split;[replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate|intro Al;unfold r in Rnz;contradiction]].
Qed.
End QcWP.

Module Qdn9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import Qa34.
Import QqL.
Import QcWP.
Lemma YhX0 {F}(s t:state 64 F)x z:
code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
w2n x<=68719476736 -> w2n z<=w2n x+32.
Proof.
intros C X Run Small;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
lia.
- destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply Yuw in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Sub:w2n((n2w 32)-(n2w r):word 64)%w=32-r).
{ rewrite word_sub_w2n by(apply WORD_LS;rewrite Rw;change(r<=32);lia);now rewrite Rw. }
assert(Fit:w2n x+w2n((n2w 32)-(n2w r):word 64)%w<dimword 64)by(rewrite Sub;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YdgR en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Fit Body)as Eq end.
injection Eq as ->;unfold word_add;rewrite w2n_n2w,N.mod_small by exact Fit;rewrite Sub;lia.
Qed.
End Qdn9.

Module Qdoa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import Qa34 Qbc5.
Import QcqY Qb8P.
Lemma Ylff {F}(s t:state 64 F)x v:
code s=Yi ->Ya s(strlit "size")x ->w2n x mod 32=0 ->w2n x/32<4294967296 ->
evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return v),t) ->v<>ValWord Yjz.
Proof.
intros C X Al Small Run ->.
destruct(YdH1 s t x Yjz C X Run(or_intror(conj Al Small)))
as(n & _ & Price & N);rewrite(N Al)in Price.
assert(B:w2n x/32<=4294967295)by lia;pose proof(YeI1 _ _ B)as Cap.
change(YSc 4294967295)with 36028809887088637 in Cap.
change(w2n Yjz)with 18446744073709551615 in Price;lia.
Qed.
Lemma Ylfm {F}(s t:state 64 F)before after fee delta:
code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->
w2n after mod 32=0 ->w2n after/32<4294967296 ->
evaluate(Ybya,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n after<=w2n before+w2n delta.
Proof.
intros C B A Al Small Run;destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Bound];[|lia].
unfold Ybya,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(YdGb _ _ _ _ _ _ _ C A Tail)as(post & sz & cv & u & zz & Cpost & Apost & After & Cu & Lu & More).
assert(Bu:Ya u(strlit "before")before)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(YdGb _ _ _ _ _ _ _ Cu Bu More)as(pre & pz & bv & v & endp & Cpre & Bpre & Before & Cv & Lv & Guard).
pose proof(Ylff post sz after cv Cpost Apost Al Small After)as Fin.
destruct(Y3u _ _ _(panLang.Return _)_ _ eq_refl Guard)as(w & Test & Branch).
cbn[eval]in Test;rewrite Lv,FLOOKUP_UPDATE in Test;cbn in Test;rewrite Lu,FLOOKUP_UPDATE in Test.
destruct cv as[[ca]| |];try discriminate Test.
assert(NotMax:bool_decide(ca=Yjz)=false)by(destruct(bool_decide(ca=Yjz))eqn:H;[apply bool_decide_spec in H;exfalso;apply Fin;rewrite H;reflexivity|reflexivity]).
change(Some(ValWord(if bool_decide(ca=Yjz)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite NotMax in Test;injection Test as <-.
cbn iota in Branch.
apply Yuw in Branch;cbn[eval extra.OPT_MMAP]in Branch;rewrite Lv,!FLOOKUP_UPDATE in Branch;cbn in Branch;rewrite Lu,!FLOOKUP_UPDATE in Branch.
unfold Ya in A,B;rewrite A,B in Branch.
destruct bv as[[cb]| |];try discriminate Branch;injection Branch as _ <-.
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qdoa.

Module Qdob.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import Qa34.
Import QbbX Qdn9 Qdoa QcWP.
Lemma YhN8 {F}(s t:state 64 F)key x name q rv:
w2n x<=68719476736 -> code s=Yi ->Ya s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z(u last:state 64 F),code u=Yi /\locals u=locals s |+ (key,ValWord z) /\w2n x<=w2n z /\
(w2n z mod 32=0 /\ w2n z<=w2n x+32) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros Small C X Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YegR en mid x out C eq_refl Body)as(z & -> & Le);
pose proof(YhX0 en mid x z C eq_refl Body Small)as Upper;
assert(Fin:z<>Yjz)by(intro H;rewrite H in Upper;change(w2n Yjz)with 18446744073709551615 in Upper;lia);
destruct(YhXY en mid x z C eq_refl Body Fin)as(_ & Al & _)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 8].
Qed.
Theorem Ylfk {F}(s t:state 64 F)cur endpoint fee delta:
code s=Yi ->Ya s(strlit "cur")cur ->Ya s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(YgYW,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n endpoint<=68719476736 ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Small.
destruct(YcJw _ _ _ _ _ _ _ C Cur Run)as(before & u & last & Cu & Lu & _ & Same & Tail);specialize(Same Al);subst before.
assert(E:Ya u(strlit "endp")endpoint)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(YhN8 _ _ _ _ _ _ _ Small Cu E Tail)as(after & v & z & Cv & Lv & Le & (Aligned & Upper) & Decision).
assert(B:Ya v(strlit "before")cur)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:Ya v(strlit "after")after)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
assert(W:w2n after/32<4294967296)by lia.
pose proof(Ylfm v z cur after fee delta Cv B A Aligned W Decision);lia.
Qed.
End Qdob.

Module Qdoc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qdob.
Theorem Ylfi {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->YG ev ->YD s ev ->Yj s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->
evaluate(YQq,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n off+w2n size<=68719476736 ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Small.
unfold YQq,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(Fit:w2n off+w2n size<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(YdgR entry mid off size out eq_refl eq_refl Fit Body)as ->.
set(endpoint:=(off+size)%w)in *.
assert(Exact:w2n endpoint=w2n off+w2n size)by(unfold endpoint,word_add;rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity).
pose proof(@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const Yjz))=Some(ValWord(if bool_decide(endpoint=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=Yjz))eqn:Z.
{ apply bool_decide_spec in Z;rewrite Z in Exact;change(w2n Yjz)with 18446744073709551615 in Exact;lia. }
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(YP _ entry mid _ Body M)).
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:Yj u ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(Yf3 32)=Some value)in Read;rewrite(YeC u ev 32 cur Eu(Yca u ev 32 Mu Fr ltac:(lia)eq_refl)Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:Ya v(strlit "cur")cur)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':Ya v(strlit "endp")endpoint)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(Ylfk v z cur endpoint fee delta(proj1 Mu)Cv Ev' Al More ltac:(lia));lia.
Qed.

Import QrP Qob QmJ QeT QJw.
Local Opaque YQq.
Theorem Ylfn {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->YG ev ->YD s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n(Yhb a b c d)+w2n(Yhb h i j k)<=68719476736 ->Yhb h i j k=n2w 0 \/
w2n(Yhb a b c d)+w2n(Yhb h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(YiK h i j k=YIc))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(Ycw8 s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(YiK h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(Yb4w en mid h i j k out A NZ))E)as(u & z & Mu & Du & Lu & Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(YiK a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YbO8 _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(YiK h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YbO8 _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(Ylfi w final ev cur _ _ fee delta Mw Fr);try assumption.
+ unfold YD;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold Yj;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdoc.

Module Qdod.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QrP QbqY Qbe.
Import Qr0 Qdoc Qb2c.
Lemma YhOw {F}(s t:state 64 F)q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\Yx mid=Yx s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
w2n dl<137438953472 /\w2n dl mod 32=0 /\
forall ev cur,YG ev ->YD s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
(f<>Yjz \/ w2n(Yhb a b c d)+w2n(Yhb h i j k)<=68719476736) ->Yhb h i j k=n2w 0 \/
w2n(Yhb a b c d)+w2n(Yhb h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YaxF entry z val(proj1 M)Body)as(f & dl & -> & Bound).
destruct(Ybnn entry z _(proj1 M)Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(Ydf _(YbP 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(YP _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A[Fin|Small].
- eapply(Ya9H entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
- eapply(Ylfn entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Small].
Qed.
End Qdod.

Module QcED.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QrP QbqY Qbe.
Import Qr0 QcrQ QrD Qrz QgM QqO QhY Qak QqL Qdr QkV QcZ Qbq Qhz QhS QZ.
Local Opaque Yi evaluate.
Import Qdod.
Theorem YfwT {F}(s t:state 64 F)rv ev(cur gas base:word 64)a b c d h i j k:
mapped s ->YG ev ->YD s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
Yj s ev 32=panSem.Word cur ->Yj s ev 64=panSem.Word gas ->
(w2n gas<18446744073709551615 \/
w2n(Yhb a b c d)+w2n(Yhb h i j k)<=w2n cur \/ w2n(Yhb a b c d)+w2n(Yhb h i j k)<=68719476736) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
Yhb h i j k=n2w 0 \/
exists len,Yj t ev 32=panSem.Word len /\w2n(Yhb a b c d)+w2n(Yhb h i j k)<=w2n len /\w2n len mod 32=0.
Proof.
intros M Fr Ev Bs Sa Sz M32 M64 Gb Al Limit Run.
destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YhOw s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
specialize(Cov ev cur Fr Ev M32 Al).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yp5 _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord Yjz))as[->|NE];[eexists;reflexivity|].
destruct(Y8g aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydf _(YbP 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
assert(Ld:eval gen(Ya7(strlit "ev")64)=Some(ValWord gas)).
{ assert(Mz':mapped z)by exact(YP _ aen z _ Add Mm).
assert(Mgn:mapped gen)by exact Mz'.
apply(YeC gen ev 64 gas EvG);[exact(Yca gen ev 64 Mgn Fr ltac:(lia)eq_refl)|unfold Yj;transitivity(memory s(ev+n2w 64)%w);[rewrite <-Mgen;reflexivity|exact M64]]. }
destruct(Y45 gen z2 ev gas tot v2 EvG Amt Ld Cr2)as(after & _ & Debit).
assert(Span:Yhb h i j k=n2w 0 \/
w2n(Yhb a b c d)+w2n(Yhb h i j k)<=w2n cur+w2n dl).
{ destruct Gb as[Gb|[Within|Small]];[apply Cov;left|right;lia|apply Cov;now right].
intro Ff;subst f;destruct(decide(ValWord tot=ValWord Yjz))as[Eq|NE].
- injection Eq as ->;change(w2n Yjz)with 18446744073709551615 in Debit;lia.
- destruct(Y8g aen z base Yjz(ValWord tot)Ha Hb Add NE)as(sum & Es & Ex);injection Es as <-.
change(w2n Yjz)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Span as[Zero|Cover];[left;exact Zero|right].
destruct(YI8 gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
 
destruct(Yp5 _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(YcX,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YP _ gen z2 _ Cr2(YP _ aen z _ Add Mm)).
assert(Active:YD een ev)by(unfold YD;now rewrite Ge).
assert(L:Yj een ev 32=Word(n2w(w2n cur)))by(unfold Yj;rewrite Ne by auto;now rewrite n2w_w2n).
assert(SzE:Ya een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,Ya;cbn;reflexivity).
pose proof(expansion_result_length een z3 ev(w2n cur) (w2n dl)v3 Me Fr Active L SzE Cr3)as L32.
rewrite <-word_add_n2w,!n2w_w2n in L32.
change(w2n cur<=2965299200)in Limit.
destruct(Ybj1 _ _ _ _ Tail4)as(Mt & _).
exists(cur+dl)%w;split;[unfold Yj;rewrite Mtl,Elast;transitivity(memory u(ev+n2w 32)%w);[reflexivity|rewrite Mt;exact L32]|].
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|rewrite N.Div0.add_mod,Al,Ald;reflexivity].
Qed.












 
Definition YiNp {F}(s:state 64 F)(cur:word 64)(width:N):Prop:=
forall z a b c d,
evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=
(Some(panSem.Return(YiK a b c d)),z) ->
w2n(Yhb a b c d)+width<=w2n cur.
End QcED.

Module Q2B.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qp4.
Import alist.
Import Qpy Ql5 QpI QnV QkV QJ QbU QZ Qnx.
Import Qrb Qyg QB5 Qbw QbqX QAF QCh Qks.
Import Qr0 Q3q Qob QeN Qbi QmJ Qbe Qax Qah Qdc QgM QcZ Qbq QaE.
Import Qbd Qhw QeT QZ1 QcED.
Import QbR8.
Local Opaque evaluate Yi guestAst.
Theorem Yeem {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(YiK a b c d)),z) ->w2n(Yhb a b c d)+1<=w2n cur \/w2n(Yhb a b c d)+1<=68719476736 \/P(Yhb a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YaaN e tg u ->Yar4 tg=true ->
tg=YaPA /\exists len offset,Yj u ev 32=panSem.Word len /\Ya u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(Yj e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
destruct ms_shape as(B0 & B1 & B2 & Bc & B3 & B4 & Bs & B5).
destruct mr_callees as(Mp & Mc & Msw & Mpc & _).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,YgM)))by(vm_compute;reflexivity).
 
rewrite B0 in R.
destruct(YeKp e _ _ _ _ _ _ u C Mp Mq R)as(v1 & z1 & b1 & ls1 & rt1 & E1 & Run1 & Sh1 & R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(YDF(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(YeC _ ev 16 sp0 Ev(Yca _ ev 16 M1 Fr ltac:(lia)eq_refl)S16)Run1)as(G1 & C16 & Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(YP _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia)N)). }
 
rewrite B1 in R1.
assert(C1:code e1=Yi)by exact(proj1 Me1).
destruct(YeKp e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2 & z2 & b2 & ls2 & rt2 & E2 & Run2 & Sh2 & R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(YDF(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(YeC _ ev 16 _ Ev1(Yca _ ev 16 M2 Fr ltac:(lia)eq_refl)C16)Run2)as(G2 & _ & Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(YP _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia)N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
 
rewrite B2,Bc in R2.
assert(C2:code e2=Yi)by exact(proj1 Me2).
destruct(Ygqx e2 _ _ _ _ u C2 Mc Mq R2)as(e3 & Call3 & R3).
destruct(call_none _ _ _ _ Call3)as(b & ls & rt & vr & z & Entry & Run & ->).
assert(FCW:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(YH2 v1 Sh1)as(a1 & b1' & c1 & d1 & ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(YiK a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(YiK(n2w 1)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb & Lst & Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:YD en ev)by(unfold YD;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->Yj en ev o=Yj e ev o).
{ intros o Ho N;unfold Yj;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
(w2n(Yhb a1 b1' c1 d1)+1<=w2n cur \/w2n(Yhb a1 b1' c1 d1)+1<=68719476736 \/P(Yhb a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs & [= <-] & Look & _).
pose proof(proj1(proj2(YbJX e(strlit "stack_pop") [] [] (Yh guestFn_stack_pop)YgM b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=Yhb a1 b1' c1 d1)in *.
assert(Class:exists len,Yj z ev 32=panSem.Word len /\(w2n off<w2n len \/ P off)).
{ destruct(classic(P off))as[Hp|Hn].
- destruct(Yj z ev 32)as[len];exists len;auto.
- assert(Bound:w2n gas<18446744073709551615 \/ w2n off+1<=w2n cur \/ w2n off+1<=68719476736)by tauto.
destruct(YfwT en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 1)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32)ltac:(rewrite Kn by lia;exact M64)Bound Al Limit Run)as[Zero|(len & Z32 & Cov & _)].
{ vm_compute in Zero;discriminate Zero. }
change(w2n(Yhb(n2w 1)(n2w 0)(n2w 0)(n2w 0)))with 1 in Cov.
exists len;split;[exact Z32|left;unfold off;lia]. }
destruct Class as(len & Z32 & Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(YP _ _ _ _ Run Men).
assert(C3:code e3=Yi)by exact(proj1 Me3).
 
rewrite B3 in R3.
destruct(YeKp e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4 & z4 & b4 & ls4 & rt4 & E4 & Run4 & Sh4 & R4).
assert(FSW:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YgM)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(YiK a1 b1' c1 d1)).
{ destruct E4 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;reflexivity. }
pose proof(Yalb(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(Ydf _(YbP 5)_ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(Yhb a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
 
assert(C4:code e4=Yi)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=YaPA /\u=e4).
{ destruct(Ya5 _ _ _ _ R4)as[(Eq & _)|(p & st & Step & More)];[rewrite <-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ More)as[(<- & <-)|(p' & st' & Step' & _)];[split;reflexivity|rewrite Bs in Step';inversion Step'].
- exfalso;rewrite B5 in More.
assert(Cst:code st=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(Ygqx st _ _ _ _ u Cst Mpc Mq More)as(t' & _ & Rr).
destruct(Ya5 _ _ _ _ Rr)as[(Eq & _)|(p' & st' & Step' & _)];[rewrite <-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(Yhb a1 b1' c1 d1);split].
- unfold Yj;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply YaS|exact Cov].
Qed.
Theorem Yh17 {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(YiK a b c d)),z) ->w2n(Yhb a b c d)+1<=w2n cur \/P(Yhb a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YaaN e tg u ->Yar4 tg=true ->
tg=YaPA /\exists len offset,Yj u ev 32=panSem.Word len /\Ya u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev L G[Low|Fits]Al Roof At Mark.
- exact(Yeem P e u tg ev cur gas M Fr Ev L G(or_introl Low)Al Roof At Mark).
- apply(Yeem P e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d R;destruct(Fits z a b c d R);tauto.
Qed.
Lemma YeIf {F}(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YaaN e tg u ->Yar4 tg=true ->
tg=YaPA /\exists len offset,Yj u ev 32=panSem.Word len /\Ya u(strlit "s")offset /\(w2n offset<w2n len \/heapEnd<=w2n offset).
Proof.
intros M Fr Ev L G Al Roof At Mark;apply(Yeem(fun off=>heapEnd<=w2n off)e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d Run;change heapEnd with 33806089704;lia.
Qed.


Theorem YiFW {F}(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/YiNp e cur 1) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YaaN e tg u ->Yar4 tg=true ->
tg=YaPA /\exists len offset,Yj u ev 32=panSem.Word len /\Ya u(strlit "s")offset /\w2n offset<w2n len.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark.
assert(Class:w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(YiK a b c d)),z) ->w2n(Yhb a b c d)+1<=w2n cur \/False)).
{ destruct Funds as[Low|Fits];[auto|right;intros;left;eapply Fits;eassumption]. }
destruct(Yh17(fun _=>False)e u tg ev cur gas M Fr Ev Len Gas Class Al Limit At Mark)
as(-> & len & off & L & O & [Fit|Bad]);[split;[reflexivity|exists len,off;auto]|contradiction].
Qed.

Theorem YjOd {F}(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YaaN e tg u ->Yar4 tg=true ->
tg=YaPA /\exists len offset,Yj u ev 32=panSem.Word len /\Ya u(strlit "s")offset /\w2n offset<w2n len.
Proof. intros;eapply(YiFW e u tg ev cur gas);eauto. Qed.
End Q2B.

Module QcWQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbwf Qq1 Q6b QY9 Qbh QiV Qbj QbE Qcy Qa1 QN QJ Qac Qaa QG QQ Qab QaQ QaE Qcc QkS Qa5 QY QaK QbA QZ Qeh Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhwr {F}(s:state 64 F)ev n:
YD s ev ->Yfv s n ->Ybh s ev 64<n.
Proof.
intros Active(child & rec & chain & E & C & Spill & ->);unfold YD in Active;rewrite Active in E;injection E as <-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail & ->);change(Ybh s ev 64<Ybh s ev 64+Ybh s ev 192+1+YgO s ev rec+Ygp s tail);lia.
Qed.
End QcWQ.

Module QmK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import asm.
Import extra.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QLr Qlg QcWQ Qbh Qcf Qga.
Import Parameters.
Definition YJA(mem:YCi) (ev:word 64):bool:=
(w2n(Y8 mem ev 32)mod 32 =? 0) && (w2n(Y8 mem ev 64) <? 18446744073709551615).
Lemma Ydxi {F}(s:state 64 F)ev:
Ydp s ev ->w2n(Y8(memory s)ev 64)<=200000000 ->YJA(memory s)ev=true.
Proof.
intros(cur & L & A)Gas;unfold YJA;apply andb_true_iff;split;[apply N.eqb_eq|apply N.ltb_lt;lia].
unfold Yj in L;unfold Y8;rewrite L;exact A.
Qed.
Lemma YloI {F}(s:state 64 F)ev d n:
YD s ev ->Ydp s ev ->Yys d s=Some n ->n<=200000001 ->
YJA(memory s)ev=true.
Proof.
intros Ev Len Check Limit;apply(Ydxi s ev Len).
assert(P:Yfv s n)by(apply Y0e;exists d;exact Check).
pose proof(Yhwr s ev n Ev P)as Below;rewrite YeIO;lia.
Qed.
Lemma YaTS {F}(s:state 64 F)ev rec:
YG ev ->Ya0 s ev rec ->Yab s ev ->YJA(memory s)ev=true ->
exists cur gas,Yj s ev 32=Word cur /\Yj s ev 64=Word gas /\w2n gas<18446744073709551615 /\
w2n cur mod 32=0 /\w2n cur<=scratchEnd.
Proof.
intros Fr(_ & _ & _ & b & h & c & f & top & _ & _ & _ & _ & _ & _ & _ & _ & Fp & _ & Ord & Below)
(fp & Fp' & Floor & Count & Fit)Test;rewrite Fp in Fp';injection Fp' as <-.
apply andb_true_iff in Test as(Al & Cap);apply N.eqb_eq in Al;apply N.ltb_lt in Cap.
exists(Y8(memory s)ev 32),(Y8(memory s)ev 64).
split;[apply Ybo|split;[apply Ybo|split;[exact Cap|split;[exact Al|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=scratchEnd)in Bound;lia.
Qed.
End QmK.

Module QRs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbwf Qq1 Q6b QY9 Qbh QiV Qbj QbE Qcy Qa1 QN QJ Qac Qaa QG QQ Qab QaQ QaE Qcc QkS Qa5 QY QaK QbA QZ Qeh Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc6 Qlg Qxx QsD QmK Qga Qaf QdC QcB QcL Qai.
Definition YazX {F} root(start:state 64 F)credit:=
forall s t n,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
Yfv s n ->n<=credit ->evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->
exists m,Yfv t m /\m<n.
Lemma YhOy {F} root(start head pre:state 64 F)credit:
mapped start ->reached root start driver head ->(exists n,Yfv head n /\n<=credit) ->
YazX root start credit ->QbE.driver_prefix head pre ->Yoc pre ->
exists n,Yfv pre n /\n<=credit.
Proof.
intros M H(n & Seed & Initial)Next Prefix;induction Prefix as[|x y Past IH On Step].
- intros _;exists n;split;[exact(YOs head(YcY head)n eq_refl eq_refl Seed)|exact Initial].
- intro Active;destruct(YeF x On)as(w & G & Pos & Tick).
destruct(IH(ex_intro _ w(conj G Pos)))as(m & P & Bound).
pose proof(Yn _ _ _ _ _ _ H(Ycf head x Past))as At.
destruct(Next x y m At(path_mapped _ _ _ _ M At)(ex_intro _ w(conj G Pos))Tick P Bound Step Active)
as(last & End & Less);exists last;split;[exact End|lia].
Qed.
Theorem YijV {F}(start:state 64 F)credit:
mapped start ->YcDK start credit ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
YazX QG.entry_call start credit ->
(forall s,reached QG.entry_call start Ycc s ->Yoc s ->
exists n,Yfv s n /\n<=credit) /\Y6H QG.entry_call start.
Proof.
intros M Roots U P Next.
assert(Heads:forall s,reached QG.entry_call start Ycc s ->Yoc s ->exists n,Yfv s n /\n<=credit).
{ intros s At Active;destruct(YU2 start s(proj1 M)At)as(head & Driver & Path).
destruct(Roots 0 U P head(N.le_0_l _)Driver)as(n & Read & Limit).
refine(YhOy _ start head s credit M Driver _ Next Path Active).
exists n;split;[apply Y0e;exists 1%nat;exact Read|exact Limit]. }
split;[exact Heads|].
intros s t n At Ms Active Tick Pot Run End;destruct(Heads s At Active)as(m & Init & Bound).
rewrite(YJn s m n Init Pot)in Bound;exact(Next s t n At Ms Active Tick Pot Bound Run End).
Qed.
End QRs.

Module Qa5l.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Open Scope N_scope.
Import QbK QJ.
Import QaA1.
Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.
Import QZc QyG.
Import QXt QsH.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbY Qa35 QbhH QaYC QG QJ Qao Qa3 QT QN QU Qac QQ Qau Qaj QdC QcB Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaYD QaIi QbfJ QzX QbhI.
Import Q6p QaMN Qa78.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q22 QT Qkq Qau Qaj Qq1 QcB QQ Qkx QJ Qi1 Qq4 QqN QN QyG QYD QG QnM Q2W Qqt.

Open Scope N_scope.

Import QbhJ.
Import Qa35.
Import Qbla QbfK.
Import Q5s Qa9m Qbc8 QaTI QaWG.

Import Qbjw QaMN Qo5 QDv.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Open Scope N_scope.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai Qaa QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.

Local Opaque YaTK baselineSubmission YT6.
Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Qbc8 Qa9m QaWG.
 
Definition YcHP {F}(start:state 64 F):=
Ygw start ->Ycmq start.


Theorem YleG input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Ycd2 start ->
YcHP start ->YbSD start ->
YbQO start ->YbPG start ->
let root:=QG.entry_call in
Ycj root start(Yh guestFn_mpt_set)YaKB /\
Ycj root start(Yh guestFn_mpt_root)Y6T /\
Ycj root start(Yh guestFn_htab_truncate)(8+YabR(2^64)) /\
(forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->Y7 u).
Proof.
intros Initial start Sites Witness Arrays Withdrawals Pools Repair root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Initial)(YQ guestAst _ s0 Initial)).
pose proof(Yad _ _ _ Initial)as B;change(base_addr start=n2w sourceBase)in B.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(P & S).
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k Initial Sites(Arrays Sites)).
exact Withdrawals. }
pose proof(Yga7 input ctxt s0 k Initial Sites Entries Witness)as Trees.
pose proof(YgIo start M B Sites Trees)as Rows.
pose proof(YkXi start M(YgG2 start M B Sites(Ygj1 start M B Rows)))as U.
pose proof(YjEl start M B Sites(YdF1 input ctxt s0 k Initial Sites(Ycpx input ctxt s0 k Initial)Entries Pools))as R.
pose proof(YhwF start(proj1 M)(Yk7w start M Repair))as Truncate.
refine(conj U(conj R(conj Truncate _))).
intros u At _;exact(YlZ start u(Yh guestFn_decode_witness_to_mpt)0 M B P S eq_refl At(N.le_0_l _)).
Qed.
End Qa5l.

Module QbSl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import alist.
Import extra.
Import QT QN QJ.
Lemma Yb9f {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "set_retdata")args b ls rt ->
exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=Yh guestFn_set_retdata /\
FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros C En.
assert(Ds:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite C,Ds in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
do 2 eexists;split;[exact Av|split;[reflexivity|cbn[ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]].
Qed.
End QbSl.

Module QG4.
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
Import QT QU Qbd QaL QaD QyX QrK QaM QJ Qac QN QaX.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YckV:list(N*exp 64):=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,Const(n2w 1));(24,RField 1(Var Local(strlit "old")))].
Definition YJ5:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")])(panLang.Return(Const(n2w 0)))).
Definition YckX:=Dec(strlit "r")One YaWs(Yagi YckV YJ5).
Theorem YfNJ {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start YckX s ->evaluate(YckX,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(YgA log n)) /\
Yva(fun a=>w2n log<=w2n a<w2n log+YH)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(YaHY s log n J N)as Addr.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(YgA log n))s)in *.
destruct(Yxp log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)YckV ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)YckV ->exists v,eval u e=Some(Val v)).
{ intros u off e L[Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;cbn[eval];try rewrite L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[exists table;exact T|exists copy;exact K|exists(Word(n2w 1));reflexivity|rewrite O;exists y;reflexivity]. }
destruct(YgWT root start en last YckV YJ5(YgA log n)ret Sizes ltac:(lia)
ltac:(apply YaS)Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold YanB;intro Inside;apply Away;lia.
Qed.
End QG4.

Module QaHU.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Definition Yb1V {F}(s:state 64 F)slot table copy flag old:=
Yj s slot 0=table /\Yj s slot 8=copy /\Yj s slot 16=flag /\Yj s slot 24=old.
Definition Yb8h(deleting:bool):=if deleting then YckV else Ybtp.
Definition YaxT(deleting:bool)(oldFlag:word_lab 64):=if deleting then Word(n2w 1)else oldFlag.
Lemma Ygd2 {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:
w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(Yagi(Yb8h deleting)tail)s ->evaluate(Yagi(Yb8h deleting)tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\globals z=globals s /\Yb1V z slot table copy(YaxT deleting flag)old /\
Yva(YanB slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:Yb8h deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(YaxT deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[YaxT eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[Yagi fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At =>
let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in
destruct(YaB(Store(YaBZ off)exp)_ st t ret eq_refl Run)as(u & Write & Tail);
let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;
let A:=fresh "Address" in assert(A:eval st(YaBZ off)=Some(ValWord(slot+n2w off)%w))by
(apply Ycqd;unfold Ya in *;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;exact R);
let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;reflexivity]);
let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(YaR4 _ _ _ _ _ _ A V Write)as(_ & Hit & Miss);
let Global:=fresh "G" in pose proof(proj2(Ybi _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(Ybi _ _ _ _ Write))as Eq;clear Run At Write A V)
in repeat lazymatch goal with Run:evaluate(Seq(Store(YaBZ ?off)?e)?q,?st)=_,At:reached ?root ?start(Seq(Store(YaBZ ?off)?e)?q)?st |- _ =>
lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e(YaxT deleting flag)Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z,Ev:evaluate(tail,?z)=_ |- _=>exists z;refine(conj At(conj Ev(conj _(conj _ _))))end.
all:try solve[congruence].
all:try solve[unfold Yb1V,Yj;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia)end]].
all:intros a Outside;unfold YanB in Outside;
repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intros ->;apply Outside;rewrite Yq by lia;lia)end].
Qed.


Definition YaHX deleting tail:=Dec(strlit "r")One YaWs(Yagi(Yb8h deleting)tail).
Theorem YeUf {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(YaHX deleting tail)s ->evaluate(YaHX deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
globals z=globals s /\Yb1V z(YgA log n)table copy(YaxT deleting flag)old /\
forall i off,w2n i<w2n n ->off+8<=32 ->Yj z(YgA log i)off=Yj s(YgA log i)off.
Proof.
intros J N Room Fit T K O At Run;pose proof(YaHY s log n J N)as Addr.
unfold YaHX in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(YgA log n))s)in *.
destruct(Yxp log n Room Fit)as(Pos & End).
destruct(Ygd2 root start en last deleting tail(YgA log n)table copy flag old ret ltac:(lia)
ltac:(apply YaS)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
intros i off Earlier Size;destruct(Yxp log i ltac:(lia)Fit)as(I & Ei).
unfold Yj;apply Away;unfold YanB;rewrite Yq by lia;lia.
Qed.
End QaHU.

Module QQq.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Theorem YjLX {F}(s t:state 64 F)l width cap frame rv:
code s=Yi ->Yo s l ->w2n l<=w2n Yy ->
Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
(forall a,cells frame a ->w2n a+8<=w2n l) ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord l /\w2n l+24<=w2n data /\Yo t hp /\w2n data+cap*width<=w2n hp<=w2n Yy /\
YAE t l data hp 0 cap width frame.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Older Run.
destruct(YaV0 s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=Yaa l(n2w 24))in *;set(hp:=Yaa data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,hp;split;[reflexivity|split;[exact(proj1 Header)|split;[exact Stop|split;[rewrite N.mul_comm;exact Room|]]]].
split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[nia|]]]]].
intros a A;specialize(Older a A);split;[lia|split;[left;lia|]].
intros off In Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq;destruct In as[<-|[<-|[<-|[]]]];pose proof(w2n_lt data);lia.
Qed.
End QQq.

Module QDS.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Definition Y86 {F}(s:state 64 F)out l data used slots width:=
YfF s l data used slots /\used<=slots /\0<slots /\0<width /\w2n l+24<=w2n data /\
Yc8X out l 24 /\Yc8X out data(slots*width).





Theorem YeeO {F}(s t:state 64 F)l width cap rv:
code s=Yi ->Yo s l ->w2n l<=w2n Yy ->
Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\Yo t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n Yy /\
forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->Y86 t out l data 0 cap width.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Run.
destruct(YaV0 s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=Yaa l(n2w 24))in *;set(stop:=Yaa data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,stop;split;[reflexivity|split;[exact Stop|split;[exact(proj1 Header)|split;[rewrite N.mul_comm;exact Room|]]]].
intros out Order;split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[exact(proj1 Header)|]]]]].
unfold Yc8X;rewrite N.mul_comm;intuition lia.
Qed.
End QDS.

Module QO7.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Definition YhQX(l data:word 64)(count cap:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists off,List.In off[0;8;16] /\a=(l+n2w off)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data /\m(l+n2w 8)%w=panSem.Word(n2w count) /\m(l+n2w 16)%w=panSem.Word(n2w cap)|}.
intros m m' Same(D & Nn & K);split;[rewrite Same;[exact D|exists 0;cbn;auto]|split;rewrite Same;[exact Nn|exists 8;cbn;auto|exact K|exists 16;cbn;auto]].
Defined.
Definition YbiK(ad:word 64)off l data count cap:=
Yayp(Yij(ad+n2w off)%w(panSem.Word l))(YhQX l data count cap).
Theorem YeT4 {F}(s t:state 64 F)out ad off l data count cap width:
Ya s(strlit "ad")ad ->Ya s(strlit "l")l ->off+8<=40 ->w2n ad+40<=w2n l ->
Y86 s out l data count cap width ->
evaluate(Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")),s)=(None,t) ->
holds(YbiK ad off l data count cap)(memory t) /\Y86 t out l data count cap width.
Proof.
intros A L Small Before Layout Put;pose proof Layout as(Words & Rest).
destruct(YbE s t _(Var Local(strlit "l"))_ l(Ybc s _ _(n2w off)A)L Put)as(_ & Field & Other).
assert(Away:forall i,List.In i[0;8;16] ->(l+n2w i)%w<>(ad+n2w off)%w).
{ intros i Member Eq;apply(f_equal w2n)in Eq;destruct Layout as(_ & _ & _ & _ & Below & _);
destruct Member as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:YfF t l data count cap).
{ destruct Words as(D & Nn & K);unfold YfF,Yj;rewrite !Other;auto;apply Away;cbn;auto. }
split;[|exact(conj Post Rest)].
split;[|exact(conj Field Post)].
intros x -> (i & Member & Eq);exact(Away i Member(eq_sym Eq)).
Qed.
Theorem YfAa {F}(s t:state 64 F)out ad off l data count cap width:
holds(YbiK ad off l data count cap)(memory s) ->Y86 s out l data count cap width ->
(forall a,cells(YbiK ad off l data count cap)a ->memory t a=memory s a) ->
Yj t ad off=panSem.Word l /\Y86 t out l data count cap width.
Proof.
intros Owned(_ & Rest)Frame;destruct(holds_local _ _ _ Frame Owned)as(_ & Field & Words);exact(conj Field(conj Words Rest)).
Qed.
End QO7.

Module QRU.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Definition Ybon off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "t")).
Lemma Ygkp {F}(s t:state 64 F)ad tab stop off:
Ya s(strlit "ad")ad -> Ya s(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->Yyf s tab stop 32 32 ->
evaluate(Ybon off,s)=(None,t) ->
YzJ t ad tab stop(Build_record_table off 32 32 4) /\globals t=globals s /\locals t=locals s /\
forall a,a<>(ad+n2w off)%w ->memory t a=memory s a.
Proof.
intros A T Small Below(Hp & Al & Bounds & Layout)Run.
destruct(YbE s t _(Var Local(strlit "t"))_ tab(Ybc s _ _(n2w off)A)T Run)as(D & Field & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(Ybi _ _ _ _ Run)as Bind.
split;[split;[split;[rewrite Dom;exact D|exact Field]|split;[exact(proj1 Bounds)|]]|tauto].
apply(YMd s t stop stop tab 32 32 YzC Layout(N.le_refl _)Dom).
intros i I;unfold Yj;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition YcJ2:list(exp 64):=YGh 32 4.
Lemma Yfx5 {F}(s t:state 64 F)tab b ls sh rv:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->
QJ.entry_call s(strlit "htab_new")YcJ2 b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
rv=ValWord tab /\exists stop,Yyf t tab stop 32 32 /\forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H Low High Al(vs & A & Look & Tick)Run.
cbn[YcJ2 YGh extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Y4k entry t tab 32 32 4 rv M H Low High Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Run)as(-> & stop & New).
split;[reflexivity|exists stop;split;[exact New|intros a Bound;exact(Ybfa entry t tab _ a M H High Bound Run)]].
Qed.
End QRU.

Module QRf.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde Qe4.
Definition Ycg9 {F}(s t:state 64 F)off ad tab stop:=
mapped t /\Yo t stop /\aligned 3 stop /\Ya t(strlit "ad")ad /\w2n tab+88<=w2n stop<=w2n Yy /\
YzJ t ad tab stop(Build_record_table off 32 32 4) /\forall a,w2n a+8<=w2n tab ->a<>(ad+n2w off)%w ->memory t a=memory s a.
Lemma YdbD {F}(s writer t:state 64 F)off ad tab stop:
mapped writer ->Ya writer(strlit "ad")ad ->Ya writer(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->
Yyf writer tab stop 32 32 ->(forall a,w2n a+8<=w2n tab ->memory writer a=memory s a) ->
evaluate(Ybon off,writer)=(None,t) ->Ycg9 s t off ad tab stop.
Proof.
intros M A T Small Old New Prior Put;pose proof New as(H & Al & Size & _).
destruct(Ygkp writer t ad tab stop off A T Small Old New Put)as(Owned & G & L & Keep).
split;[exact(YP _ writer _ _ Put M)|split;[unfold Yo;rewrite G;exact H|split;[exact Al|split;[unfold Ya;rewrite L;exact A|split;[exact Size|split;[exact Owned|]]]]]].
intros a Low Away;rewrite Keep by exact Away;exact(Prior a Low).
Qed.
Definition YbU2 off p:prog 64:=DecCall(strlit "t")One(strlit "htab_new")YcJ2(Seq(Ybon off)p).
Definition YbT0 off p:prog 64:=Seq(YaCg 32 4)(Seq(Ybon off)p).
Lemma Ylvq {F}(s t:state 64 F)off p ad tab ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(YbU2 off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(YbU2 off p)s p u /\Ycg9 s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M H Low High Al A Small Old Run;pose proof(YYy _ _ _ _ _ s t ret Run)as Tick.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(YbU2 off p)s)Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:QJ.entry_call s(strlit "htab_new")YcJ2 b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Yfx5 s z tab b ls rt val M H Low High Al Entry Get)as(-> & stop & New & Prior).
destruct(YaB(Ybon off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:Ya writer(strlit "t")tab)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[exact(YdbD s writer u off ad tab stop(YP _ _ _ _ Get M)Aw T Small Old New Prior Put)|split;[exact Tail|exact EndMem]]].
Qed.


Lemma YhEs {F}(s t:state 64 F)off p ad tab ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(YbT0 off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(YbT0 off p)s p u /\Ycg9 s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H Low High Al A Small Old Run.
destruct(YaB(YaCg 32 4)_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(YaB(Ybon off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(Yc4G s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity)Call)as(T & (stop & New) & Prior).
destruct(YcW s mid(Some(strlit "t"))_ _ Call)as(b & ls & sh & v & fin & Entry & E & Frame & Loc).
assert(Am:Ya mid(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(YdbD s mid u off ad tab stop(YP _ _ _ _ Call M)Am T Small Old New Prior Put)|exact Tail]].
Qed.
End QRf.

Module QajT.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Definition Ya2C width cap:list(exp 64):=[Const(n2w width);Const(n2w cap)].
Lemma YeeP {F}(s t:state 64 F)width cap b ls sh l rv:
mapped s ->Yo s l ->w2n l<=w2n Yy ->0<width ->0<cap ->width*cap<dimword 64 ->
QJ.entry_call s(strlit "lst_new")(Ya2C width cap)b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\Yo t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n l ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->Y86 t out l data 0 cap width.
Proof.
intros M Hp Limit W K Fit(vs & A & Look & Tick)Run;pose proof(proj1 M)as C.
cbn[Ya2C extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YeeO entry t l width cap rv C Hp Limit eq_refl eq_refl W K Fit Run)as(data & stop & -> & End & Below & Span & New).
exists data,stop;split;[reflexivity|split;[exact End|split;[exact Below|split;[exact Span|split;[|exact New]]]]].
intros a Low;exact(YavT entry t l _ a M Hp Limit Low Run).
Qed.
Definition YbU7 off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")).
Theorem Yfrp {F}(s u t:state 64 F)width cap off l ad:
mapped s ->Yo s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ya2C width cap),s)=(None,u) ->
evaluate(YbU7 off,u)=(None,t) ->
exists data stop,Yo t stop /\Ya t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(YbiK ad off l data 0 cap)(memory t) /\Y86 t out l data 0 cap width.
Proof.
intros C Hp Limit Ad Before Small W K Fit Make Put.
destruct(YcW s u(Some(strlit "l"))_ _ Make)as(b & ls & sh & rv & z & Entry & Run & Same & Loc).
destruct(YeeP s z width cap b ls sh l rv C Hp Limit W K Fit Entry Run)as(data & stop & -> & End & Below & Span & Old & New).
assert(L:Ya u(strlit "l")l)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Ad).
destruct(Ybi _ _ _ _ Put)as(LocT & GT).
assert(Ht:Yo t stop).
{ unfold Yo;rewrite GT;change(Yo(Yl u)stop);rewrite Same;exact End. }
assert(At:Ya t(strlit "ad")ad)by(unfold Ya;rewrite LocT;exact A).
exists data,stop;split;[exact Ht|split;[exact At|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbE u t _(Var Local(strlit "l"))_ l(Ybc u _ _(n2w off)A)L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;rewrite(f_equal(fun x=>memory x a)Same:memory u a=memory z a);exact(Old a Low).
- intros out Order.
refine(YeT4 u t out ad off l data 0 cap width A L Small Before _ Put).
change(Y86(Yl u)out l data 0 cap width);rewrite Same;exact(New out Order).
Qed.
End QajT.

Module QarI.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import QajT Qde Qe4.
Definition YcJ1 {F}(s t:state 64 F)width cap off l ad data stop:=
mapped t /\Yo t stop /\Ya t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(YbiK ad off l data 0 cap)(memory t) /\Y86 t out l data 0 cap width.
Definition YcfS width cap off p:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ya2C width cap))(Seq(YbU7 off)p).
Definition YbU0 width cap off p:prog 64:=DecCall(strlit "l")One(strlit "lst_new")(Ya2C width cap)(Seq(YbU7 off)p).
Lemma Yfrq {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->Yo s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(YcfS width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(YcfS width cap off p)s p u /\YcJ1 s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H High A Old Small W K Fit Run.
destruct(YaB(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ya2C width cap))_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(YaB(YbU7 off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(Yfrp s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data & stop & Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(YP _ mid _ _ Put(YP _ s _ _ Call M))|exact Post]|exact Tail]].
Qed.
Lemma YiJZ {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->Yo s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(YbU0 width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(YbU0 width cap off p)s p u /\YcJ1 s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(YYy _ _ _ _ _ s t ret Run)as Tick.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(YbU0 width cap off p)s)Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:QJ.entry_call s(strlit "lst_new")(Ya2C width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(YeeP s z width cap b ls rt l val M H High W K Fit Entry Get)as(data & stop & -> & End & Below & Span & Older & New).
destruct(YaB(YbU7 off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:Ya writer(strlit "l")l)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybi _ _ _ _ Put)as(Loc & G).
assert(Hp:Yo u stop)by(unfold Yo;rewrite G;exact End).
assert(Au:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|exact EndMem]]].
split;[exact(YP _ writer _ _ Put(YP _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbE writer u _(Var Local(strlit "l"))_ l(Ybc writer _ _(n2w off)Aw)L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(YeT4 writer u out ad off l data 0 cap width Aw L Small Old(New out Order)Put).
Qed.
End QarI.

Module QPj.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import QajT QaW.
Import Qaa Qaf QarI QcN.
Definition YVS:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")])(panLang.Return(Var Local(strlit "ad"))).
Definition YcPn:=YbU0 40 4 16(YcfS 16 4 24(YcfS 24 2 32 YVS)).


Definition YarD {F}(s:state 64 F)out ad off l data cap width:=
holds(YbiK ad off l data 0 cap)(memory s) /\Y86 s out l data 0 cap width.
Lemma Ycqw {F}(s t:state 64 F)w k off l ad data stop oldoff oldlist olddata cap width out:
YcJ1 s t w k off l ad data stop ->off+8<=40 ->oldoff+8<=40 ->oldoff<>off ->
w2n ad+40<=w2n oldlist ->w2n oldlist+24<=w2n l ->
YarD s out ad oldoff oldlist olddata cap width ->YarD t out ad oldoff oldlist olddata cap width.
Proof.
intros(_ & _ & _ & Below & Span & Older & _)NewOff OldOff Diff Order Low(Owned & Layout).
assert(Frame:forall a,cells(YbiK ad oldoff oldlist olddata 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j & In & ->)];apply Older.
- rewrite Yq by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt l);lia);lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(pose proof(w2n_lt l);lia);lia. }
split;[exact(holds_local _ _ _ Frame Owned)|exact(proj2(YfAa s t out ad oldoff oldlist olddata 0 cap width Owned Layout Frame))].
Qed.
Theorem YiBG {F}(s t:state 64 F)ad l ret:
mapped s ->Yo s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(YcPn,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)nonce code balance_data nonce_data code_data stop,
reached YcPn s YVS caller /\evaluate(YVS,caller)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\mapped caller /\Ya caller(strlit "ad")ad /\Yo caller stop /\
w2n l+24<=w2n balance_data /\w2n balance_data+160<=w2n nonce /\
w2n nonce+24<=w2n nonce_data /\w2n nonce_data+64<=w2n code /\
w2n code+24<=w2n code_data /\w2n code_data+48<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
YarD caller out ad 16 l balance_data 4 40 /\
YarD caller out ad 24 nonce nonce_data 4 16 /\YarD caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(YiJZ s t 40 4 16 _ l ad ret M H High A Old ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(u & fin & bd & nonce & P1 & First & Rest & Mem).
pose proof First as(Mu & Hu & Au & Hd1 & Span1 & _);change(w2n bd+160<=w2n nonce<=w2n Yy)in Span1.
destruct(Yfrq u fin 16 4 24 _ nonce ad ret Mu Hu(proj2 Span1)Au ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Rest)as(v & nd & code & P2 & Second & More).
pose proof Second as(Mv & Hv & Av & Hd2 & Span2 & _);change(w2n nd+64<=w2n code<=w2n Yy)in Span2.
destruct(Yfrq v fin 24 2 32 YVS code ad ret Mv Hv(proj2 Span2)Av ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)More)as(caller & cd & stop & P3 & Third & Last).
pose proof Third as(Mc & Hc & Ac & Hd3 & Span3 & _);change(w2n cd+48<=w2n stop<=w2n Yy)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_ & _ & _ & _ & _ & F1 & _);destruct Second as(_ & _ & _ & _ & _ & F2 & _);destruct Third as(_ & _ & _ & _ & _ & F3 & _).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_ & _ & _ & _ & _ & _ & B);pose proof Second as(_ & _ & _ & _ & _ & _ & Nn);pose proof Third as(_ & _ & _ & _ & _ & _ & C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:YarD v out ad 16 l bd 4 40)by(eapply Ycqw;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply Ycqw;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply Ycqw;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
End QPj.

Module QS5.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbd Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import Qbs Qaa QcQ QadL.
Definition YkzY f:=f=strlit "htab_new" \/f=strlit "lst_new".
Definition YhRm f:=YkzY f \/f=strlit "htab_set".


Definition YetW(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YUw:=match YetW(Yh guestFn_bal_ensure_account)with Seq _ p=>p|_=>Skip end.
Definition Y3h:=YetW YUw.
Section Fields.
Context {F:Type} (root:prog 64)(start:state 64 F)(ad a:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Low:w2n a+8<=w2n ad.
Hypothesis Cap:w2n ad+40<=dimword 64.
Hypothesis Writers:forall f(vs:list(panSem.v 64))b ls rt en u val,YhRm f ->lookup_code Yi f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.














End Fields.
End QS5.

Module QacZ.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Definition Yfx6 {F}(s:state 64 F)tab bound size stride:=YyJ s bound tab size stride YzC \/
YHO s bound tab size stride(fun _ _ _ _=>True).
End QacZ.

Module QUT.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import Qaa QRf QPj QS5.
Lemma YaMN {F}(s t:state 64 F)ad tab stop next off(writes:list N):
mapped s ->mapped t ->YzJ s ad tab stop(Build_record_table off 32 32 4) ->
off+8<=40 ->w2n ad+40<=w2n tab ->w2n stop<=w2n next ->~List.In off writes ->
(forall j,List.In j writes ->j+8<=40) ->
(forall a,w2n a+8<=w2n stop ->(forall j,List.In j writes ->a<>(ad+n2w j)%w) ->memory t a=memory s a) ->
YzJ t ad tab next(Build_record_table off 32 32 4).
Proof.
intros Ms Mt((Domain & Field) & Bounds & Table)Small Above Grow Diff Which Stable.
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mt)).
split;[split;[rewrite Dom;exact Domain|]|split;[lia|]].
- unfold Yj;cbn[record_offset];rewrite Stable;[exact Field|rewrite Yq by(pose proof(w2n_lt tab);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt tab);lia).
assert(j=off)by lia;subst;contradiction.
- apply(YMd s t stop next tab 32 32 YzC Table Grow Dom).
intros i I;unfold Yj;rewrite Stable;[reflexivity|rewrite Yq by(pose proof(w2n_lt stop);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Example ensure_fields_schedule:Y3h=YbU2 0(YbT0 8 YcPn).
Proof. reflexivity. Qed.
Definition YcRo {F}(s:state 64 F)out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop:=
YzJ s ad tab1 stop(Build_record_table 0 32 32 4) /\YzJ s ad tab2 stop(Build_record_table 8 32 32 4) /\
YarD s out ad 16 l1 d1 4 40 /\YarD s out ad 24 l2 d2 4 16 /\YarD s out ad 32 l3 d3 2 24.
Theorem YeqV {F}(s t:state 64 F)ad tab1 ret:
mapped s ->Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(Y3h,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,reached Y3h s YVS caller /\evaluate(YVS,caller)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\mapped caller /\Ya caller(strlit "ad")ad /\Yo caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->YcRo caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(Ylvq s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem).
destruct(YhEs u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2).
destruct(YiBG v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:YzJ v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(YaMN u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YzJ v ad tab l1(Build_record_table off 32 32 4) ->
YzJ caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(YaMN v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[rewrite ensure_fields_schedule;exact(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yq in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End QUT.

Module Qr1.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Definition YhQD {F}(s:state 64 F)tab bound:=YyJ s bound tab 20 24 YzC \/
YHO s bound tab 20 24(fun _ _ _ _=>True).


Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite <-IH].
destruct Edge;try reflexivity;
match goal with Run:evaluate(_,_)=_ |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))end.
Qed.
End Qr1.

Module QXW.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QUT.


Lemma YeUg {F}(s t:state 64 F)out ad off l data cap width(stop:word 64):
YarD s out ad off l data cap width ->off+8<=40 ->w2n ad+40<=w2n l ->w2n l+24<=w2n stop ->
(forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory t a=memory s a) ->YarD t out ad off l data cap width.
Proof.
intros(Owned & Layout)Small Before End Frame.
assert(Keep:forall a,cells(YbiK ad off l data 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j & In & ->)];[apply Frame;rewrite Yq by(pose proof(w2n_lt l);lia);lia|].
destruct In as[<-|[<-|[<-|[]]]];apply Frame;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(holds_local _ _ _ Keep Owned)|exact(proj2(YfAa s t out ad off l data 0 cap width Owned Layout Keep))].
Qed.
End QXW.

Module QxM.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Lemma YeUb {F}(s t:state 64 F)rv:
code s=Yi ->evaluate(YVS,s)=(Some(panSem.Return rv),t) ->
exists tab key,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\Ya s(strlit "addr")key.
Proof.
intros C Run;destruct(YaB(Call(Some(None,None))_ _)_ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(YcW s mid None _ _ Call)as(b & ls & sh & v & z & (vs & Args & Look & Tick) & E & Frame & Loc).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(globals s)(strlit "bal_accounts"))as[tab|]eqn:T in Args;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Args;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "ad"))as[ad|]in Args;[injection Args as <-|discriminate Args].
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
inversion Sh as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky Rest2];subst.
destruct tab as[[w]| |];try discriminate Ty;destruct key as[[q]| |];try discriminate Ky;exists w,q;auto.
Qed.
Example accounts_key_preserved:forallb(Qah.entry_ok(strlit "bal_accounts")YgW)(functions guestAst)=true /\keeps_key(strlit "bal_accounts")YgW Y3h=true.
Proof. vm_compute;split;reflexivity. Qed.
End QxM.

Module Qx1.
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
Import Qlw Qe2 Qaq QfL QbT.
Import QwW.
Import Q5m Qapy Qco QaI Qs5.
Import Qo0 QXj QlE Qmx.
Import Qnd QO7.
Definition Y43 {F}(s t:state 64 F)(segments:word 64->N->Prop):=
forall b len a,segments b len ->YA b len a ->memory t a=memory s a.
Definition YacP {F}(s:state 64 F)segments(owns:state 64 F->word 64->Prop)value:=
forall t,Y43 s t segments ->owns t value.
Definition Ym3 {F}(s:state 64 F)heap tab size stride segments owns:=
YyJ s heap tab size stride segments \/
(YHO s heap tab size stride(Yvl segments tab stride) /\
YgQ s tab(n2w size*n2w 8)%w(YacP s segments owns)).
Theorem Ykj7 {F}(s t:state 64 F)tab heap key value ret size stride lanes segments owns:
Ym3 s heap tab size stride segments owns ->YacP s segments owns value ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,Yct key size a ->exists b len,segments b len /\YA b len a) ->
w2n key+size<=dimword 64 ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->
sourceBase<=w2n tab ->YkQ size ->stride=8*lanes ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n Yy /\
Ym3 t stop tab size stride segments owns /\Ywi t tab(owns t).
Proof.
intros In New Bounds Query Fit Hp A Limit Base Width Str M T K V Run.
assert(Write:exists stop,Yo t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n Yy /\
YHO t stop tab size stride(Yvl segments tab stride) /\
forall b len a,segments b len ->YA b len a ->memory t a=memory s a).
{ destruct In as[Empty|(Live & _)].
- destruct(YbZc s t tab heap size stride segments key value ret Empty Bounds Hp Limit M T K V Run)as(H & Live & Frame).
exists heap;split;[exact H|split;[exact A|split;[lia|auto]]].
- destruct(YcpJ s t tab heap key value ret size stride lanes segments Live Bounds Query Fit Hp A Limit Base Width Str M T K V Run)
as((stop & Ptr & Al & End & Post) & Frame);exists stop;auto 7. }
destruct Write as(stop & Ptr & Al & End & Post & Frame).
assert(Move:forall v,YacP s segments owns v ->YacP t segments owns v).
{ intros v Old u Next;apply Old;intros b len a Segment Within;rewrite(Next b len a Segment Within);exact(Frame b len a Segment Within). }
assert(Rows:YgQ t tab(n2w size*n2w 8)%w(YacP t segments owns)).
{ apply(YgH3 s t tab heap size stride segments key value ret _);try assumption;[|apply Move;exact New].
destruct In as[Empty|(Table & Old)];[now left|right;split;[exact Table|exact(YbRF s tab _ _ _ Move Old)]]. }
exists stop;split;[exact Ptr|split;[exact Al|split;[exact End|split;[right;auto|]]]].
apply(YdEr t tab stop size stride _ _ Post).
exact(YbRF t tab _ _ _(fun v Known=>Known t(fun _ _ _ _ _=>eq_refl))Rows).
Qed.
End Qx1.

Module QzI.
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
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):
YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,Ytq tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor & Nodes & _) & KeyFloor & Keys & _)End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import QkA Qx1 QaO.
Definition YoK(segments:word 64->N->Prop) (base stop b:word 64)len:=segments b len \/(b=base /\len=w2n stop-w2n base).
Theorem YfWq {F}(s t:state 64 F)heap stop tab size stride lanes segments owns floor:
Ym3 s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->YkQ size ->
floor<=w2n tab ->(forall b len,segments b len ->floor<=w2n b /\w2n b+len<=w2n heap) ->
(forall a,floor<=w2n a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
Ym3 t stop tab size stride(YoK segments heap stop)owns.
Proof.
intros In Grows Dom Endian Step Width TabFloor Bounds Same.
set(more:=YoK segments heap stop).
assert(Widen:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
Yvl segments tab stride ks ns ord cap ->Yvl more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold Ynz;repeat split;right;lia. }
assert(Move:forall v,YacP s segments owns v ->YacP t more owns v).
{ intros v Owned future Next;apply Owned;intros b len a Old InCell.
rewrite(Next b len a(or_introl Old)InCell);apply Same;destruct InCell;specialize(Bounds b len Old);lia. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(YMd s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;unfold Yj;apply Same;destruct Empty as(ks & ns & ord & half & ((Nf & Nr & _) & Kf & Kr & _) & _ & _ & _ & _ & _ & _ & End & _);rewrite Yq by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:YxL t tab ks ns ord size stride(2*half)pos next).
{ apply(YaHm s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
intros b len a Seg[In1 In2];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg)as Bound.
pose proof Layout as((Tn & No & _) & Tk & Kn & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;lia. }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Yb5u s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<32 ->memory t(YbJ ns i(n2w k))=memory s(YbJ ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply Same;rewrite(YqO ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold Yfa in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

Theorem Yesi {F}(s t:state 64 F)heap stop tab size stride lanes segments owns:
Ym3 s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->YkQ size ->
(forall b len,segments b len ->w2n b+len<=w2n heap) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->
Ym3 t stop tab size stride(YoK segments heap stop)owns.
Proof.
intros In Grow Dom Byte Step Width Bounds Same.
apply(YfWq s t heap stop tab size stride lanes segments owns 0 In Grow Dom Byte Step Width(N.le_0_l _)).
- intros b len Seg;exact(conj(N.le_0_l _)(Bounds b len Seg)).
- intros a _;apply Same.
Qed.
End QzI.

Module Q2m.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbw QbU QaL Qax Qjb Qo2 Qaf QdF QiW Qfo Qt4.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Q3T QU QY Qja QaK6 QWX QmM Qac.
Definition YgSl:=Yvy(map strlit["htab_get";"bal_list_remove_idx";"htab_del"]).
Definition YgSm p:=p=Yh guestFn_bal_remove_change \/p=Yh guestFn_remove_storage_write.
Lemma YkGE p:YgSm p ->cell_body(fun _ _=>false)YgSl p=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition YdRt {F}(s:state 64 F)(frame:heap_assertion):=exists l data n width,
Ya s(strlit "l")l /\Ya s(strlit "esz")(n2w width) /\Yj s l 0=panSem.Word data /\Yj s l 8=panSem.Word(n2w n) /\
0<width /\width+32<dimword 64 /\w2n data+n*width<=dimword 64 /\
forall a,cells frame a ->a<>(l+n2w 8)%w /\(w2n a+8<=w2n data \/w2n data+n*width<=w2n a).
Definition YkGG {F}(en:state 64 F)(frame:heap_assertion):=exists tab nodes order root bytes current cap live tag,
Ya en(strlit "t")tab /\YFk en tab nodes order root bytes current cap live tag /\0<w2n current /\
Yh8(cells frame)(YarG tab nodes order cap).
Theorem YhRn {F} root(s t:state 64 F)frame ret:
YgSm root ->code s=Yi ->
(forall u,reached root s(Yh guestFn_bal_list_remove_idx)u ->YdRt u frame) ->
(forall u v,reached root s(Yh guestFn_htab_del)u ->
evaluate(Yh guestFn_htab_del,u)=(Some(panSem.Return(ValWord(n2w 1))),v) ->YkGG u frame) ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Helper C Rows Deletes Run a Owned.
refine(YaGb root s a C(fun _=>false)(fun _ _=>false)YgSl _
ltac:(intros;discriminate)ltac:(intros;discriminate)_(YkGE root Helper)_ _ _(reached_root _ _)Run I).
intros f vs body ls rt Allowed Lookup u v rv At E.
apply existsb_exists in Allowed as(g & Member & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In g[strlit "htab_get";strlit "bal_list_remove_idx";strlit "htab_del"])in Member.
pose proof(YN _ _ C _ _ At)as Cu.
destruct Member as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_get).
exact(YeWJ(Yh guestFn_htab_get)u v _ a Cu ltac:(vm_compute;reflexivity) (f_equal snd table_reader_effects)E).
- lookup_merge_table_body Lookup(Yh guestFn_bal_list_remove_idx).
destruct(Rows u At)as(l & data & n & width & L & W & D & Nn & Pos & Small & Fit & Apart).
destruct(Apart a Owned)as(H & A);exact(YbDl u v l data n width rv Cu L W D Nn Pos Small Fit E a H A).
- lookup_merge_table_body Lookup(Yh guestFn_htab_del).
destruct(classical_dec(rv=ValWord(n2w 1)))as[->|Miss].
+ destruct(Deletes u v At E)as(tab & ns & ord & root' & bytes & current & cap & live & tag & T & Index & Pos & Sep).
change(holds(Yij a(memory u a))(memory v)).
apply(Yf9y u v tab ns ord root' bytes current cap live tag _ Index Pos Cu T E);[|reflexivity].
intros x -> Hit;exact(Sep a Owned Hit).
+ pose proof(Ya07 u v rv Cu E Miss)as Same;rewrite(f_equal(@memory 64 F)Same:memory v=memory u);reflexivity.
Qed.
End Q2m.

Module QaNi.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Definition Yeis:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "code"))
(Seq(Store(increment(strlit "e")(n2w 16))(loc "code_len"))(panLang.Return(Const(n2w 0)))).
Lemma Yfky {F}(s t:state 64 F)ptr codeval len ret:
Ya s(strlit "e")ptr ->Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len ->
w2n ptr+24<=w2n Yy ->evaluate(Yeis,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 24 ->memory t a=memory s a.
Proof.
intros P C L Fit E a Away.
destruct(YaB(Store(increment(strlit "e")(n2w 8))(loc "code"))_ _ _ _ eq_refl E)as(u & Put & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & SetLen & End).
pose proof(return_state _ _ _ _ End)as ->.
destruct(YbE s u _(loc "code")_ _(Ybc s _ _(n2w 8)P)C Put)as(_ & _ & W).
pose proof(proj1(Ybi _ _ _ _ Put))as Loc.
assert(Pu:Ya u(strlit "e")ptr)by(unfold Ya;rewrite Loc;exact P).
assert(Lu:Ya u(strlit "code_len")len)by(unfold Ya;rewrite Loc;exact L).
destruct(YbE u v _(loc "code_len")_ _(Ybc u _ _(n2w 16)Pu)Lu SetLen)as(_ & _ & V).
change(memory v a=memory s a);rewrite V,W;try reflexivity;
intros Eq;subst a;unfold outside_bytes in Away;rewrite Yq in Away by(pose proof(w2n_lt Yy);lia);lia.
Qed.
Definition YcEQ {F}(s t:state 64 F)width(frame:heap_assertion)rv:=
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n Yy /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Definition Yf9K width listarg tail:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]
(DecCall(strlit "e")One(strlit "lst_upsert_idx")[listarg;Const(n2w width);loc "idx"]tail).
Theorem YfxV {F} root(start s t:state 64 F)frame width listarg tail ret:
code start=Yi ->reached root start(Yf9K width listarg tail)s ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w width) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->YcEQ u v width frame rv) ->
(forall(writer fin:state 64 F)ptr,Ya writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n Yy ->evaluate(tail,writer)=(Some(panSem.Return ret),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(Yf9K width listarg tail,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Ensure Upsert WriteRow Run a Own.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & A & Look & Enter & Get & Post & Tail & Exit & _).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ ad Enter Get a Own)as Before.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Post Tail)as(vs2 & body2 & ls2 & rt2 & slot & z & fin & Args & Look2 & Enter2 & Push & Post2 & Write & End & _).
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)[?e;?w;?k]=_=>set(caller:=st)in *;change(extra.OPT_MMAP(eval caller)[listarg;Const(n2w width);loc "idx"]=Some vs2)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller listarg)as[listval|]in Args;[|discriminate Args];destruct(eval caller(loc "idx"))as[idx|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look2;rewrite(YN _ _ C _ _ Post),Decl in Look2;destruct(_ && _)%bool eqn:Shape in Look2;[injection Look2 as <- <- <-|discriminate Look2].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Tl R1];subst;inversion R1 as[|? ? ? ? Tw R2];subst;inversion R2 as[|? ? ? ? Ti R3];subst.
destruct listval as[[l]| |];try discriminate Tl;destruct idx as[[iw]| |];try discriminate Ti.
destruct(Upsert _ _ _ l iw Enter2 eq_refl eq_refl eq_refl Push)as(ptr & -> & Fit & Keeps).
lazymatch type of Write with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ekey Akey;unfold writer,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
destruct(Keeps a Own)as(Away & Prior).
pose proof(WriteRow writer fin ptr(YaS _ _ _)Same Fit Write a Away)as Last.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(f_equal(fun x=>memory x a)End)(eq_trans Last(eq_trans Prior Before)))).
Qed.
Theorem YhQK {F} root(start s t:state 64 F)frame codeval len ret:
code start=Yi ->reached root start(Yh guestFn_add_code_change)s ->
Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 24) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->YcEQ u v 24 frame rv) ->
evaluate(Yh guestFn_add_code_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Len Ensure Upsert Run.
refine(YfxV root start s t frame 24 _ Yeis ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(Yfky writer fin ptr codeval len ret Slot);try assumption;
unfold Ya;rewrite Bind by discriminate;assumption.
Qed.
End QaNi.

Module QaOA.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Definition Yfsr:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "post_balance"))(panLang.Return(Const(n2w 0))).
Lemma YcCR {F}(s t:state 64 F)ptr key payload ret:
Ya s(strlit "e")ptr ->FLOOKUP(locals s)key=Some payload ->shape_of payload=Comb[One;One;One;One] ->
w2n ptr+40<=w2n Yy ->evaluate(Seq(Store(increment(strlit "e")(n2w 8))(Var Local key))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 40 ->memory t a=memory s a.
Proof.
intros P Value Shape Fit Run a Away.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
assert(Width:forall v,eval s(Var Local key)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v E;change(FLOOKUP(locals s)key=Some v)in E;rewrite Value in E;injection E as <-.
pose proof(length_flatten_eq_size_of_shape payload ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity. }
assert(Off:w2n(ptr+n2w 8)%w=w2n ptr+8)by(apply Yq;pose proof(w2n_lt Yy);lia).
destruct(YKr _(Var Local key)s u None _ 32(Ybc s _ _(n2w 8)P)ltac:(rewrite Off;pose proof(w2n_lt Yy);lia)Width Put)as(_ & Writes).
apply Writes;unfold Ylg,outside_bytes in *;rewrite Off;lia.
Qed.
Theorem YhQJ {F} root(start s t:state 64 F)frame payload ret:
code start=Yi ->reached root start(Yh guestFn_add_balance_change)s ->
FLOOKUP(locals s)(strlit "post_balance")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 40) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->YcEQ u v 40 frame rv) ->
evaluate(Yh guestFn_add_balance_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Shape Ensure Upsert Run.
refine(YfxV root start s t frame 40 _ Yfsr ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(YcCR writer fin ptr(strlit "post_balance")payload ret Slot);try assumption.
rewrite Bind by discriminate;exact Value.
Qed.
End QaOA.

Module Qb9f.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QrJ.
Definition YeLD:=Panop Mul[loc "i";Const(n2w 16)].
Definition YdHR:=Op Add[loc "p";YeLD;Const(n2w 8)].
Definition Ygsg:=Cmp Lower(panLang.Load One YdHR)(loc "new_nonce").
Definition YcY4:=If Ygsg(Store YdHR(loc "new_nonce"))Skip.
Definition Ycto:=Seq YcY4(panLang.Return(Const(n2w 0))).
Definition Ygse:=Cmp Equal(panLang.Load One(Op Add[loc "p";YeLD]))(loc "idx").
Definition nonce_step:=Seq(If Ygse Ycto Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma Ygsd {F}(s t:state 64 F)r:evaluate(Ycto,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold Ycto;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(YcY4,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(Yih YcY4 eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma YjNO {F}(s t:state 64 F)data i n val ret:
Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "new_nonce")val ->
i<n ->w2n data+n*16<=dimword 64 ->evaluate(Ycto,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a data(n*16) ->memory t a=memory s a.
Proof.
intros P Id V Lt Fit Run a Away.
destruct(YaB YcY4 _ s t ret eq_refl Run)as(u & Put & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
unfold YcY4 in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
destruct(eval s Ygsg)as[[[test]| | ]|]in Put;try discriminate Put.
destruct(negb _)in Put;[|rewrite(evaluate_eqn Skip)in Put;now injection Put as <-].
assert(Addr:eval s YdHR=Some(ValWord(data+n2w(i*16+8))%w)).
{ unfold YdHR,YeLD;cbn[eval extra.OPT_MMAP loc];rewrite P,Id.
change(Some(ValWord(data+((n2w i*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord(data+n2w(i*16+8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbE s u _(loc "new_nonce")_ _ Addr V Put)as(_ & _ & Cells).
apply Cells;intro Eq;subst a;unfold outside_bytes in Away;rewrite Yq in Away by nia;lia.
Qed.
Lemma Ygsl {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(nonce_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(Ycto,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold nonce_step in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ygse)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(Ycto,s))as[[res|]u]eqn:R in E;[|contradiction(Ygsd _ _ _ R)].
injection E as <- <-;pose proof(Ygsd _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybc _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem YcY3 {F}(data:word 64)n val a:
w2n data+n*16<=dimword 64 ->outside_bytes a data(n*16) ->
forall i(s t:state 64 F)r,i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "new_nonce")val ->
evaluate(While remove_guard nonce_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Fit Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le P Id Nn V E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(Ygsl(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(YjNO(dec_clock s)u data i n val);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;try exact G;
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import Qac.
Lemma YdHT {F} i(s t:state 64 F):
Ya s(strlit "i")(n2w i) ->evaluate(While remove_guard nonce_step,s)=(None,t) ->Yl t=Yl s.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Id E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|now injection E as <-].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(Ygsl(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl);rewrite Case in IH,E;apply IH;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact E].
Qed.
End Qb9f.

Module QbXc.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Definition Ya6C:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";Const(n2w 16)]
(Seq(Store(loc "e")(loc "idx"))(Seq(Store(increment(strlit "e")(n2w 8))(loc "new_nonce"))(panLang.Return(Const(n2w 0))))).
Lemma YdHO {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->
YAE s l data hp count cap 16 frame ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(Ya6C,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Layout Id Value Run a O.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root Ya6C s)Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YgI4 entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(ptr & -> & Fit & Keeps).
destruct(YaB(Store(loc "e")(loc "idx"))_ _ _ _ eq_refl Tail)as(u & Put & Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:Ya writer(strlit "e")ptr)by(apply YaS).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:Ya writer(strlit "new_nonce")val)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(YbE writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(Ybi _ _ _ _ Put))as LU.
assert(Su:Ya u(strlit "e")ptr)by(unfold Ya;rewrite LU;exact S).
assert(Vu:Ya u(strlit "new_nonce")val)by(unfold Ya;rewrite LU;exact Nv).
destruct(YcM _ _ _ _ _ _ Next)as(v & PutN & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(YbE u v _(loc "new_nonce")_ _(Ybc u _ _(n2w 8)Su)Vu PutN)as(_ & _ & CellsN).
destruct(Keeps a O)as(Away & Before).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory v a),CellsN,Cells;[exact Before| |];
intro Eq;subst a;unfold outside_bytes in Away;try rewrite Yq in Away by(pose proof(w2n_lt Yy);lia);lia.
Qed.
End QbXc.

Module Q9d.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import Qb9f QbXc Qab Q21 Qak QY QPi QcJ QdB QaP Qac.
Definition YawW:=Dec(strlit "n")One(YkL(strlit "l")8)
(Dec(strlit "p")One(YkL(strlit "l")0)
(Dec(strlit "i")One(Const(n2w 0))(Seq(While remove_guard nonce_step)Ya6C))).
Definition YeLG {F}(s:state 64 F)l hp frame:=exists data n cap,YAE s l data hp n cap 16 frame.
Ltac Yan5 := unfold Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Theorem YhQM {F} root(start s t:state 64 F)frame idx val ret:
mapped start ->reached root start(Yh guestFn_add_nonce_change)s ->
Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) ->
(forall u l,reached root start YawW u ->Ya u(strlit "l")l ->exists hp,Yo u hp /\w2n hp<=w2n Yy /\YeLG u l hp frame) ->
evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M At Id Value Ensure Layout Run a O;pose proof(proj1 M)as C.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ _ Enter Get a O)as Account.
destruct(Yacx _ _ _ _ _ _ _ _ _ Post Tail)as(x & u & Read & Here & After & Mem).
destruct(Yhm _ _ _ Read)as(l & ->).

destruct(Layout _ l Here(YaS _ _ _))as(hp & H & High & data & n & cap & Lay).
pose proof Lay as((D & Nn & K) & Size & Pos & Width & Span & Apart).
assert(Fit:w2n data+n*16<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(Yacx _ _ _ _ _ _ _ _ _ Here After)as(count & u2 & ReadN & Here2 & Tail2 & Mem2).
pose proof(Yaeb _ l 8(n2w n)count(YaS _ _ _)Nn ReadN)as ->.
destruct(Yacx _ _ _ _ _ _ _ _ _ Here2 Tail2)as(base & u3 & ReadP & Here3 & Tail3 & Mem3).
lazymatch type of ReadP with eval ?st _=_=>set(count_st:=st)in * end.
pose proof(Yaeb count_st l 0 data base ltac:(unfold count_st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)D ReadP)as ->.
destruct(Yacx _ _ _ _ _ _ _ _ _ Here3 Tail3)as(i & fin & ReadI & Here4 & Final & Mem4);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)Ya6C,scan)=(Some(panSem.Return ret),fin))in Final.
assert(Ps:Ya scan(strlit "p")data)by(unfold scan,count_st;Yan5).
assert(Is:Ya scan(strlit "i")(n2w 0))by(apply YaS).
assert(Ns:Ya scan(strlit "n")(n2w n))by(unfold scan,count_st;Yan5).
assert(Vs:Ya scan(strlit "new_nonce")val)by(unfold scan,count_st;Yan5).
assert(Xs:Ya scan(strlit "idx")idx)by(unfold scan,count_st;Yan5).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a),Mem,Mem2,Mem3,Mem4.
transitivity(memory scan a);[|exact Account].
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;exact(YcY3 data n val a Fit ltac:(destruct(Apart a O)as(_ & Away & _);unfold outside_bytes in *;lia)0 scan fin _ ltac:(lia)Ps Is Ns Vs R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(YdHT 0 scan q Is R)as Same.
assert(Lq:Ya q(strlit "l")l).
{ unfold Ya;rewrite(Ybl(strlit "l") (While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);unfold scan,count_st;Yan5. }
assert(Mq:mapped q)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Here4(seq_right_run _ _ _ _ R))).
assert(Hq:Yo q hp)by(change(Yo(Yl q)hp);rewrite Same;exact H).
assert(Layq:YAE q l data hp n cap 16 frame)by(change(YAE(Yl q)l data hp n cap 16 frame);rewrite Same;exact Lay).
rewrite <-(f_equal(fun st=>memory st a)Same:memory q a=memory scan a).
refine(YdHO q fin l data hp n cap frame idx val ret Mq Hq High Lq Layq _ _ Final a O).
all:unfold Ya;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(Ybl key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end.
Qed.
End Q9d.

Module QmA.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Definition Ywc(regions:word 64->N->Prop)(b:word 64)(len:N):=
exists base size,regions base size /\w2n base<=w2n b /\w2n b+len<=w2n base+size.
Definition YJv {F}(s:state 64 F)regions ad off width:=
exists l data n cap,Yj s ad off=Word l /\YfF s l data n cap /\n<=cap /\0<cap /\0<width /\
w2n ad+40<=w2n l /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n Yy /\Ywc regions l 24 /\Ywc regions data(cap*width).
Definition YEP {F}(s:state 64 F)regions ad:=
YJv s regions ad 16 40 /\YJv s regions ad 24 16 /\YJv s regions ad 32 24.
Lemma Yc5W {F}(s:state 64 F)regions ad off width l hp frame:
YJv s regions ad off width ->Yj s ad off=Word l ->owned_below frame hp ->
(forall x,cells frame x ->forall base size,regions base size ->QrJ.outside_bytes x base size) ->
exists data n cap,w2n l+24<=w2n data /\YAE s l data hp n cap width frame.
Proof.
intros(l' & data & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & (h & k & Head & Hl & Hh) & (b & len & Buf & Bl & Bh))Local Bound Away.
rewrite Local in Slot;injection Slot as <-.
exists data,n,cap;split;[exact Before|split;[exact Words|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]]].
intros x Own;split;[exact(Bound x Own)|split].
- destruct(Away x Own b len Buf);unfold QrJ.outside_bytes;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Eq by(pose proof(w2n_lt data);lia);
destruct(Away x Own h k Head);lia.
Qed.
Lemma YdHq {F}(s:state 64 F)out regions ad off l data cap width:
w2n ad+40<=w2n l ->YarD s out ad off l data cap width ->Ywc regions l 24 ->
Ywc regions data(cap*width) ->YJv s regions ad off width.
Proof.
intros Order((_ & Field & Header) & Words & Used & Cap & Width & Before & SepH & SepD)H D.
exists l,data,0,cap;exact(conj Field(conj Words(conj Used(conj Cap(conj Width(conj Order(conj Before(conj(proj2 SepD)(conj H D))))))))).
Qed.
Theorem Yhvb {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop segments residents:
YcRo s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
YacP s(YoK segments ad stop)(fun u=>YEP u(YoK residents ad stop))ad.
Proof.
intros(_ & _ & Bal & Nonce & Code)Before L1 D1 L2 D2 L3 D3 u Same.
assert(Frame:forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory u a=memory s a).
{ intros a Low High;apply(Same ad(w2n stop-w2n ad)a(or_intror(conj eq_refl eq_refl)));unfold YA;lia. }
assert(Cover:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->Ywc(YoK residents ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
split;[|split].
- apply(YdHq u out _ ad 16 l1 d1 4 40);[lia|exact(YeUg s u out ad 16 l1 d1 4 40 stop Bal ltac:(lia)Before ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(YdHq u out _ ad 24 l2 d2 4 16);[lia|exact(YeUg s u out ad 24 l2 d2 4 16 stop Nonce ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(YdHq u out _ ad 32 l3 d3 2 24);[lia|exact(YeUg s u out ad 32 l3 d3 2 24 stop Code ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
Qed.

Lemma YkKE {F}(s:state 64 F)regions ad lo hi:
YEP s regions ad ->YEP s(YoK regions lo hi)ad.
Proof.
intros(B & N & C);assert(Extend:forall off width,YJv s regions ad off width ->
YJv s(YoK regions lo hi)ad off width).
{ intros off width(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Before & Span & (b & k & Head & L & R) & (b' & k' & Buf & L' & R')).
exists l,d,n,cap;split;[exact Slot|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,k;split;[left;exact Head|auto].
- exists b',k';split;[left;exact Buf|auto]. }
split;[apply Extend;exact B|split;apply Extend;assumption].
Qed.
Lemma YkKr {F}(s:state 64 F)hp tab segments regions lo hi:
Ym3 s hp tab 20 24 segments(fun u=>YEP u regions) ->
Ym3 s hp tab 20 24 segments(fun u=>YEP u(YoK regions lo hi)).
Proof.
intros[Empty|(Layout & Values)];[left;exact Empty|right;split;[exact Layout|]].
refine(YbRF s tab _ _ _ _ Values).
intros ptr Known u Same;apply YkKE;exact(Known u Same).
Qed.
End QmA.

Module Qxe.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Inductive account_list_kind := BalanceList | NonceList | CodeList.
Definition Yvm kind:N:=match kind with BalanceList=>16|NonceList=>24|CodeList=>32 end.
Definition Ywv kind:N:=match kind with BalanceList=>40|NonceList=>16|CodeList=>24 end.
Definition Ydgg(l data:word 64)bytes(b:word 64)len:=
(b=l /\len=24) \/(b=data /\len=bytes).
Definition YeAm(l1 l2 l3 d1 d2 d3:word 64)kind:=match kind with
|BalanceList=>Ydgg l1 d1 160|NonceList=>Ydgg l2 d2 64|CodeList=>Ydgg l3 d3 48 end.
Theorem YeBz {F}(s:state 64 F)out ad off l data cap width:
w2n ad+40<=w2n l ->YarD s out ad off l data cap width ->
YJv s(Ydgg l data(cap*width))ad off width.
Proof.
intros O L;apply(YdHq s out _ ad off l data cap width O L).
- exists l,24;split;[left;auto|lia].
- exists data,(cap*width);split;[right;auto|lia].
Qed.
Theorem Yf1L {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop:
YcRo s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
let regions:=YeAm l1 l2 l3 d1 d2 d3 in
(forall k,YJv s(regions k)ad(Yvm k)(Ywv k)) /\
(forall k b len,regions k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) /\
forall k j,k<>j ->forall b len q size,regions k b len ->regions j q size ->YS b len q size.
Proof.
intros(_ & _ & Bal & Nonce & Code)Before L1 D1 L2 D2 L3 End regions;split.
- intros[];[apply(YeBz s out ad 16 l1 d1 4 40)|apply(YeBz s out ad 24 l2 d2 4 16)|apply(YeBz s out ad 32 l3 d3 2 24)];try lia;assumption.
- split.
+ intros[]b len[(-> & ->)|(-> & ->)];lia.
+ intros[] []Distinct b len q size[(-> & ->)|(-> & ->)] [(-> & ->)|(-> & ->)];try contradiction;unfold YS;lia.
Qed.
End Qxe.

Module QaiO.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Definition YcGv(ad:word 64)k(zones:word 64->N->Prop) (a:word 64):=
a=(ad+n2w(Yvm k))%w \/ exists b len,zones b len /\YA b len a.
Lemma Ycza {F}(s t:state 64 F)zones ad k:
YJv s zones ad(Yvm k)(Ywv k) ->
(forall a,YcGv ad k zones a ->memory t a=memory s a) ->
YJv t zones ad(Yvm k)(Ywv k).
Proof.
intros(l & data & n & cap & Field & Words & Used & Cap & Width & Order & Before & Span & Head & Buf)Same.
assert(Pub:holds(YbiK ad(Yvm k)l data n cap)(memory s)).
{ split;[|exact(conj Field Words)].
intros x Own(i & Off & Eq);change(x=(ad+n2w(Yvm k))%w)in Own;subst x;apply(f_equal w2n)in Eq.
assert(Small:Yvm k<=32)by(destruct k;cbn;lia).
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite(Yq ad(Yvm k)),(Yq l i)in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:holds(YbiK ad(Yvm k)l data n cap)(memory t)).
{ apply(holds_local _(memory s)(memory t));[|exact Pub].
intros x[F0|(i & Off & ->)];apply Same;[left;exact F0|right].
destruct Head as(b & len & R & Low & High);exists b,len;split;[exact R|unfold YA].
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(pose proof(w2n_lt data);lia);lia. }
destruct Post as(_ & Fld & Hdr);exists l,data,n,cap;exact(conj Fld(conj Hdr(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))).
Qed.
End QaiO.

Module Qmu.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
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
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qas.
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9 QbX.
Import Qeb QeB.
Import Qaq.
Definition YB9 bs pl rows n log bo arr(buf:word 64):=
Ybp bs pl rows n log bo arr buf(buf+n2w 64)%w.
Lemma YfxH bs pl rows n log bo arr builder hp buf:
w2n(builder:word 64)<=w2n buf ->w2n buf+64<=w2n hp ->
forall b len,YB9 bs pl rows n log bo arr buf b len ->
(exists base size,Ybp bs pl rows n log bo arr builder hp base size /\
w2n base<=w2n b /\ w2n b+len<=w2n base+size /\ 24<=len) \/
Ybp bs pl rows n log bo arr builder hp b len.
Proof.
intros Low End b len[B|[P|[R|[J|[(-> & ->)|Cell]]]]];try solve[right;unfold Ybp;tauto].
left;exists builder,(w2n hp-w2n builder);split;[unfold Ybp;cbn[YoM Ypo];tauto|].
cbn[YoM Ypo];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yh6V {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
w2n builder<=w2n buf ->w2n buf+64<=w2n hp ->
YdC s hp(Ybp bs pl rows n log bo arr builder hp)members ->
YdC s hp(YB9 bs pl rows n log bo arr buf)members.
Proof.
intros Low End(Live & Peers);split;[|exact Peers].
intros r In;destruct(Live r In)as(Ready & Frame);split;[exact Ready|].
intros b len c k Own Seg;destruct(YfxH bs pl rows n log bo arr builder hp buf Low End b len Own)
as[(base & size & Cover & L & R & _)|Same];[|exact(Frame b len c k Same Seg)].
pose proof(Frame base size c k Cover Seg)as Away;unfold YS in *;lia.
Qed.
End Qmu.

Module QaD7.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qar Qa4 Q3S Qdp Qbx Qaq QZ.
Open Scope N_scope.

Lemma YcR0 {F}(s:state 64 F)hp r:
Yay s hp r ->YbQv(Yv r)(Yas r)(YV r)s.
Proof.
intros R.
assert(Head:YV r(Yv r)88)by(left;auto).
pose proof(proj2(Yc1 s hp r _ _ R Head))as Room.
destruct R as(Base & Width & Wide & Min & Al & An & Ao & End & [E|P]).
- destruct E as(Layout & Header & Empty).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _).
apply(YiAQ s(Yv r)(Yas r)(YV r));[pose proof(w2n_lt hp);lia|exact Count|].
exists(Yv r),88;split;[exact Head|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- destruct P as(pos & next & Live & Range & Twice).
eapply(YhBo s(Yv r)_ _ _(Yas r) (table_stride r) (table_lanes r)_ pos next _ Live(proj2 Range)Al eq_refl).
intros b len a Seg In;exists b,len;exact(conj Seg In).
Qed.
End QaD7.

Module Qy2.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yv src).
Hypothesis Dst:Ya start(strlit "dst")(Yv dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:Yas src=Yas dst.
Hypothesis Unique:List.NoDup(map Yv(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition YdxI(s:state 64 F):=exists h a,
Yo s h /\aligned 3 h /\w2n hp<=w2n h<=w2n Yy /\
YdC s h owns(pre++Ydt dst a::post) /\
forall b n x,Ymx owns(pre++post)b n ->YA b n x ->memory s x=memory start x.
Lemma YiWP s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->YdxI(Yl s) ->YdxI(Yl t).
Proof.
intros At Run(h & a & H & A & (Low & Hi) & Group & Same).
change(YdC s h owns(pre++Ydt dst a::post))in Group.
assert(Inside:List.In src(pre++Ydt dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(YcR0 s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ydnd initial start s(Yv src)(Yv dst)_(proj1 M)Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
assert(ND:List.NoDup(map Yv(pre++Ydt dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
destruct(Yapa s t h owns pre(Ydt dst a)post key value rv Group ND
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(Yas(Ydt dst a))with(Yas dst);rewrite <-Width;
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(Yas(Ydt dst a))with(Yas dst);rewrite <-Width;exact Fit)
H A Hi(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))T K V Run)as(stop & new & P & Al & Span & Kept & Keep).
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem Yf38 t rv:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdC start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->YdxI t.
Proof.
intros H A Hi G Run;apply(YbAB start YdxI(YN _ _(proj1 M)_ _ Root)YiWP t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|intros;reflexivity]]]].
Qed.
End Union.
End Qy2.

Module Qaym.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Definition active_record_cells(bs tx:word 64)(members:list table_instance)(x:word 64):=
YA bs 80 x \/YA tx 72 x \/exists r b len,List.In r members /\YV r b len /\YA b len x.
Lemma YcGR {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall old fresh,List.Forall2(YaP en bs) (block_rows++[YaC])old -> List.Forall2(YaP en tx)tx_rows fresh ->
YdC en hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->
YaV last bs pl rows n bo arr tx log builder.
Proof.
intros(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Old old fresh Block Tx Gr).
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(YwA en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qaym.

Module QKU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Definition Yo5 {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
Yaj s ts 32 tab /\Yj s tab 24=Word(n2w 0).


Definition YaHb name off:exp 64:=panLang.Load One(panLang.Op asm.Add[Var Global(strlit name);panLang.Const(n2w off)]).
Lemma YbGD {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yaj s base off tab ->eval s(YaHb name off)=Some(ValWord tab).
Proof. intros G(D & V);cbn[YaHb eval extra.OPT_MMAP];rewrite G;change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yj in V;now rewrite V|contradiction]. Qed.
Definition YQN:=Dec(strlit "outer")One(YaHb "ts" 32)
(Dec(strlit "bouter")One(YaHb "bs" 32)Ydhr).
Definition YjW2(p:prog 64):=match p with
|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_get" /\k=strlit "bouter")
|panLang.Call _ f[Var Local k;_]=>bool_decide(f=strlit "htab_union_into" /\k=strlit "binner")
|_=>false end.


Section Selected.
Variable site:prog 64.
Hypothesis selected:YjW2 site=true.






End Selected.
End QKU.

Module Qbpa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import QKU Qbl Qah Qba.
Definition YfaT(p:prog 64):=match p with
|Dec k _(panLang.Load _(panLang.Op asm.Add[Var Global g;panLang.Const off]))_=>bool_decide(k=strlit "outer" /\g=strlit "ts" /\off=n2w 32)
|_=>false end.
Example storage_decl_checks:
forallb(YaE YfaT Ybhi)(functions guestAst)=true /\
excludes_site YfaT Ybhi(Dec(strlit "bouter")One(YaHb "bs" 32)Ydhr)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yc3P {F}(s dest:state 64 F)p q:reached(Seq p q)s YQN dest ->
code s=Yi ->excludes_site YfaT Ybhi p=true ->exists t,
evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t YQN dest.
Proof.
intros R C Closed;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaT _ _(proj1 storage_decl_checks)_ _ _ _ C Closed Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]].
Qed.
End Qbpa.

Module QWS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).




Import QaX QaB QZ Qac.
Lemma YbqY {F}(s t:state 64 F)rv:Yo5 s ->evaluate(YQN,s)=(Some(panSem.Return rv),t) ->Yl t=Yl s.
Proof.
intros(ts & tab & Ts & Slot & Count)Run;unfold YQN in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & A & ->);rewrite(YbGD _ "ts" ts 32 tab Ts Slot)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(b & u1 & _ & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cap & u2 & LoadedValue & D & ->).
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(ix & last & [= <-] & Loop & ->).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
rewrite(evaluate_eqn(While _ _))in Loop;cbn[evaluate_body eval set_var set_locals locals]in Loop;rewrite !FLOOKUP_UPDATE in Loop.
cbn[negb]in Loop;rewrite evaluate_eqn in Loop;injection Loop as _ <-;reflexivity.
Qed.
End QWS.

Module Qb9g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import QaEw QfS QCp Qbx QT QU QQ QG Qad Qae QcV Qar Qaq QaL QaO.
Open Scope N_scope.
Theorem Yfjs {F}(s t:state 64 F)bo arr idx w dest key val ret hp a d e(owns:word 64->N->Prop):
mapped s ->withdrawal_tables s bo arr idx w ->Yo s hp ->
YdC s hp owns(Yain w a d e) ->
(forall b n,YVn w bo arr b n ->owns b n) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop a' d' e',Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YdC t stop owns(Yain w a' d' e') /\
(forall b n cell,owns b n ->YA b n cell ->memory t cell=memory s cell).
Proof.
intros M State Hp Group RowIncluded Bounds Select Low Before T K V Run.
destruct State as(old & aa & dd & ee & P & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _).
unfold Yo in P;rewrite Hp in P;injection P as <-.
pose proof(YdeX w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=YlX dest a \/target=YlX dest d \/target=YlX dest e ->
(forall q,List.In q others ->Yv target<>Yv q) ->
(forall q,List.In q(target::others) ->List.In q(Yain w a d e)) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YdC t stop owns(Ydt target new::others) /\(forall b n cell,owns b n ->YA b n cell ->memory t cell=memory s cell)).
{ intros target others Which Diff Included.
assert(Group':YdC s hp owns(target::others))by(exact(YahB _ _ _ _ _ Included Group)).
assert(Addr:Yv target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yas target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(Ybga s t hp owns target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact(RowIncluded _ _ O)|exact C])
ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Owned C;apply(Frame b n cell);[left;exact Owned|exact C]. }
Ltac withdrawal_suffix_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[YlX Yv]in Eq;lia.
Ltac suffix_members:=intros q;cbn[Yain List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(YlX(w_bt w)a)[YlX(w_rd w)d;YlX(w_wr w)e](or_introl eq_refl)ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,new,d,e;auto 8.
- destruct(Work(YlX(w_rd w)d)[YlX(w_bt w)a;YlX(w_wr w)e](or_intror(or_introl eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,new,e;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply YahB;[|exact G];suffix_members.
- destruct(Work(YlX(w_wr w)e)[YlX(w_bt w)a;YlX(w_rd w)d](or_intror(or_intror eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,d,new;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply YahB;[|exact G];suffix_members.
Qed.
End Qb9g.

Module Qand.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaG Qar Qa4 Qe0 Qc9 Qds QaI QY QZ.
Open Scope N_scope.

Lemma Yejk {F}(s:state 64 F)h1 h2 tab key1 key2 stride1 stride2 a1 a2:
YWK s h1 tab key1 stride1 a1 ->YWK s h2 tab key2 stride2 a2 ->a1=a2.
Proof.
destruct a1 as[k1 n1 o1 half1],a2 as[k2 n2 o2 half2].
intros(_ & _ & _ & _ & E1 & pos1 & next1 & live1 & slots1 & L1 & H1 & _)
(_ & _ & _ & _ & E2 & pos2 & next2 & live2 & slots2 & L2 & H2 & _).
cbn[YcT array_keys array_nodes array_order array_half]in *.
destruct L1 as(_ & _ & _ & _ & _ & _ & _ & (_ & K1) & (_ & N1) & _ & (_ & O1)).
destruct L2 as(_ & _ & _ & _ & _ & _ & _ & (_ & K2) & (_ & N2) & _ & (_ & O2)).
pose proof(proj2(H1 80 _(or_intror(or_intror(or_introl eq_refl)))))as C1.
pose proof(proj2(H2 80 _(or_intror(or_intror(or_introl eq_refl)))))as C2.
rewrite C1 in C2;injection C2 as Eq.
change((2*half1)mod dimword 64=(2*half2)mod dimword 64)in Eq.
change(w2n o1+(2*half1+1)*8<=w2n h1)in E1;change(w2n o2+(2*half2+1)*8<=w2n h2)in E2.
rewrite !N.mod_small in Eq by(first[pose proof(w2n_lt h1);lia|pose proof(w2n_lt h2);lia]).
assert(half1=half2)by lia;congruence.
Qed.
End Qand.

Module QcWR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaDi QjW Qck QaD Qfy QYX QaO QaT QdD Qbx QdR Q34 QaI QY Qa4 Qar Qe0 QaG Qand Qae QaL Qan.
Open Scope N_scope.
Lemma YjbA {F}(s:state 64 F)buf log bs bt bo arr ts hp:
Yxu s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(Yaa ts(n2w 72))=w2n ts+72 ->records_in_order s ts(Yaa ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,Yaj s ts 8 rd /\Yaj s ts 16 wr /\Yaj s ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix,w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yaj s ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\Yj s tab 24=Word(n2w 0)) /\
YdC s hp(fun b n=>YaLP buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[YlX bt a;YlX rd d;YlX wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct(Ygai s buf log bs bt bo arr ts hp Block Key Log Out Buf Step Rows)as(rd & wr & storage & a & d & e & Read & Write & Slot & Lr & Lw & Ls & End & (Items & Pairs)).
pose proof Block as(_ & _ & Floor & OldGap & OldEnd & _).
change(w2n YF)with 2701132496 in Floor.
destruct Rows as(rd' & endr & Rlo & (Rslot & Rsize & Rt) & Rtop & wr' & endw & Wlo & (Wslot & Wsize & Wt) & Wtop & More).
destruct Read as(Rdom & Rword);destruct Write as(Wdom & Wword).
destruct Rslot as(_ & RA);destruct Wslot as(_ & WA).
change(Yj s ts 8=Word rd')in RA;change(Yj s ts 16=Word wr')in WA.
rewrite Rword in RA;injection RA as <-;rewrite Wword in WA;injection WA as <-.
assert(Span:forall tab h rr aa aa',Yay s h(YlX tab aa') ->Yay s hp(YlX tab aa) ->YV(YlX tab aa)rr=YV(YlX tab aa')rr).
{ intros tab h rr aa aa' (B1 & W1 & L1 & C1)(B2 & W2 & L2 & C2).
assert(Eq:aa=aa')by(eapply Yejk;[apply YJM;exact C2|apply YJM;exact C1]).
now subst. }
destruct(Yedn _ _ _ _ _ Block)as(ab & BR & _).
destruct(YcT8 _ _ _ _ Rt ltac:(unfold sourceBase;lia))as(ar & RR & _).
destruct(YcT8 _ _ _ _ Wt ltac:(unfold sourceBase;lia))as(aw & WR & _).
assert(Later:forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yaj s ts(record_offset row)tab /\w2n endw<=w2n tab /\w2n tab+88<=w2n hp /\Yj s tab 24=Word(n2w 0)).
{ intros row In;destruct(YaCE _ _ _ _ _ row In More)as(tab & end_ & Lo & (Place & Size & ks & ns & ord & half & Layout & _) & Hi).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _);exists tab;split;[exact Place|split;[exact Lo|split;[lia|exact Count]]]. }
assert(Suf:w2n endw<=w2n storage).
{ set(row:=Build_record_table 32 20 24 8).
destruct(Later row ltac:(unfold row;cbn[tx_rows List.tl List.In];tauto))as(x & (_ & X) & Le & _).
change(Yj s ts 32=Word x)in X;rewrite(proj2 Slot)in X;injection X as <-;exact Le. }
exists rd,wr,storage,a,d,e;split;[exact(conj Rdom Rword)|split;[exact(conj Wdom Wword)|split;[exact Slot|split;[exact Lr|split;[exact Lw|split;[exact Ls|split;[exact End|]]]]]]].
exists endw;split;[lia|split;[exact Suf|split;[exact Later|]]].
split;[|exact Pairs];intros q In;destruct(Items q In)as(Ready & Apart).
split;[exact Ready|intros b n c k[Owned|(-> & ->)]Seg;[exact(Apart _ _ _ _ Owned Seg)|right]].
destruct In as[<-|[<-|[<-|[]]]];
first[rewrite(Span _ _ _ _ _ BR Ready)in Seg;pose proof(Yc1 _ _ _ _ _ BR Seg);lia
|rewrite(Span _ _ _ _ _ RR Ready)in Seg;pose proof(Yc1 _ _ _ _ _ RR Seg);lia
|rewrite(Span _ _ _ _ _ WR Ready)in Seg;pose proof(Yc1 _ _ _ _ _ WR Seg);lia].
Qed.
End QcWR.

Module Qcho.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaDi QjW Qck QaD Qfy QYX QaO QaT QdD Qbx QdR Q34 QaI QY Qa4 Qar Qe0 QaG Qand Qae QaL Qan.
Open Scope N_scope.
Import QcWR QCp Qc1 QG QQ QN QJ Qai Q4H QaFP Qad QaN QjX Qby.
Lemma Yjeq {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YEB s bo arr idx ->
exists hp buf log bs bt ts,FLOOKUP(globals s)sk_key=Some(ValWord buf) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yaj t bs 72 bt /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\Yo t hp /\
exists rd wr storage a d e,Yaj t ts 8 rd /\Yaj t ts 16 wr /\Yaj t ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix,w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yaj t ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\Yj t tab 24=Word(n2w 0)) /\
YdC t hp(fun b n=>YaLP buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[YlX bt a;YlX rd d;YlX wr e].
Proof.
intros M B At U P Cut Run S;destruct S as(hp & buf & log & bs & bt & H & Sk & J & Cap & Low & Key & Past & Gap & Fields & Rows).
destruct(YtK start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
pose proof(Yc2f s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_ & _ & (h & Ph & Fit & Hi) & _);rewrite H in Ph;injection Ph as <-.
exists stop,buf,log,bs,bt,hp;split;[exact Sk|split;[exact J|split;[exact(proj1 Old)|split;[exact(proj1(proj2 Old))|split;[exact Ts|split;[exact Q|]]]]]].
exact(YjbA t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New).
Qed.
End Qcho.

Module QaXN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import QaEw QfS QCp Qbx QT QU QQ QG Qad Qae QcV Qar Qaq QaL QaO.
Open Scope N_scope.
Import Qb9g Qcho QaDi QaT QY QaI QZ.
Definition YdLh {F}(s:state 64 F)tx(suffix stop:word 64):=forall row,List.In row(List.tl(List.tl tx_rows)) ->
exists tab,Yaj s tx(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n(stop:word 64) /\Yj s tab 24=Word(n2w 0).
Definition YgBG w bo arr(suffix stop:word 64)b n:=
YVn w bo arr b n \/(b=suffix /\n=w2n stop-w2n suffix).
Definition Yasp {F}(s:state 64 F)w bo arr(suffix stop:word 64):=
w2n(w_ts w)+72<=w2n suffix /\88<=w2n suffix /\w2n suffix+88<=w2n stop /\YdLh s(w_ts w)suffix stop /\
exists hp a d e,Yo s hp /\w2n stop<=w2n hp /\
YdC s hp(YgBG w bo arr suffix stop)(Yain w a d e).
Lemma YeQh {F}(s t:state 64 F)w suffix stop:
YdLh s(w_ts w)suffix stop ->w2n(w_ts w)+72<dimword 64 ->memaddrs t=memaddrs s ->
(forall b n cell,((b=w_ts w /\n=72) \/ (b=suffix /\n=w2n stop-w2n suffix)) ->YA b n cell ->memory t cell=memory s cell) ->
YdLh t(w_ts w)suffix stop.
Proof.
intros Rows Fit Domain Frame row In;destruct(Rows row In)as(tab & (D & W) & Lo & Hi & Count).
assert(Off:record_offset row+8<=72)by(cbn[tx_rows List.tl List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];lia).
assert(Ptr:Yj t(w_ts w)(record_offset row)=Yj s(w_ts w)(record_offset row)).
{ unfold Yj;apply(Frame(w_ts w)72);[left;auto|unfold YA;rewrite Yq by lia;lia]. }
assert(C:Yj t tab 24=Yj s tab 24).
{ unfold Yj;apply(Frame suffix(w2n stop-w2n suffix));[right;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt stop);lia);lia]. }
exists tab;split;[split;[rewrite Domain;exact D|now rewrite Ptr]|exact(conj Lo(conj Hi(eq_trans C Count)))].
Qed.
Theorem Yhqb {F}(s t:state 64 F)bo arr idx w suffix stop dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->Yasp s w bo arr suffix stop ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yasp t w bo arr suffix stop.
Proof.
intros M State(Order & Low & Room & Rows & hp & a & d & e & H & Top & Group)Select L Bound T K V Run.
pose proof(YcFG s bo arr idx w hp State H)as Size.
set(owns:=YgBG w bo arr suffix stop)in *.
assert(Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[Old|(-> & ->)];[exact(Size _ _ Old)|lia]).
destruct(Yfjs s t bo arr idx w dest key val ret hp a d e owns M State H Group ltac:(intros;left;assumption)Bounds Select L Bound T K V Run)
as(next & a' & d' & e' & N & Al & Span & G & Fm).
assert(End:w2n(w_ts w)+72<dimword 64).
{ destruct(Size(w_ts w)72 ltac:(apply YdyT;unfold header_segment;auto));pose proof(w2n_lt hp);lia. }
split;[exact Order|split;[exact Low|split;[exact Room|split;[|]]]].
- apply(YeQh s t w suffix stop Rows End(proj1(evaluate_invariants _ _ _ _ Run))).
intros b n x Sel C;apply(Fm b n x);[destruct Sel as[(-> & ->)|Suf];[left;apply YdyT;unfold header_segment;auto|right;exact Suf]|exact C].
-
exists next,a',d',e';split;[exact N|split;[lia|exact G]].
Qed.
End QaXN.

Module QUs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Definition YLO off:=panLang.Call(Some(None,None))(strlit "htab_union_into")[YaHb "bs" off;YaHb "ts" off].
End QUs.

Module QLU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT Qaq QZ QaB Qav Qah.
Import QUs QCp.
Definition YvD {F}(s:state 64 F)(ts:word 64)(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->Yaj s ts off tab /\Yj s tab 24=Word(n2w 0).
Definition YD5(ts cell:word 64)(pins:list(N*word 64))(a:word 64):=
a=cell \/ a=(ts+n2w 16)%w \/ exists off tab,List.In(off,tab)pins /\(a=(ts+n2w off)%w \/a=(tab+n2w 24)%w).
Lemma YaQf {F}(s t:state 64 F)ts cell pins:
YvD s ts pins ->memaddrs t=memaddrs s ->
(forall a,YD5 ts cell pins a ->memory t a=memory s a) ->YvD t ts pins.
Proof.
intros Rows D Keep off tab In;destruct(Rows off tab In)as((Dom & Slot) & Zero).
assert(Ptr:YD5 ts cell pins(ts+n2w off)%w)by(right;right;exists off,tab;auto).
assert(Count:YD5 ts cell pins(tab+n2w 24)%w)by(right;right;exists off,tab;auto).
split;[split;[now rewrite D|unfold Yj in *;now rewrite Keep by exact Ptr]|unfold Yj in *;now rewrite Keep by exact Count].
Qed.
Definition YcFA {F}(s:state 64 F)w suffix stop:
YdLh s(w_ts w)suffix stop ->exists pins,map fst pins=[24;32;48] /\YvD s(w_ts w)pins.
Proof.
intros Rows.
destruct(Rows(Build_record_table 24 52 56 32)ltac:(cbn[tx_rows List.tl List.In];tauto))as(x & A & _ & _ & B).
destruct(Rows(Build_record_table 32 20 24 8)ltac:(cbn[tx_rows List.tl List.In];tauto))as(y & C & _ & _ & D).
destruct(Rows(Build_record_table 48 32 32 8)ltac:(cbn[tx_rows List.tl List.In];tauto))as(z & E & _ & _ & G).
exists[(24,x);(32,y);(48,z)];split;[reflexivity|intros off tab[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];auto].
Qed.
End QLU.

Module QUa.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import Qbx QaO Qar QaL Qa9 Qa4 QbI Qbm.
Import lemmas.
Import Parameters.
Import QLU.
Definition YZ2(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off(map record_offset tx_rows).

Lemma Ydc3 off:List.In off(map record_offset tx_rows) ->off+8<=72.
Proof.
cbn[tx_rows map record_offset List.In];intro H.
repeat(destruct H as[<-|H];[lia|]);contradiction.
Qed.

Lemma Ya1n pins:
map fst pins=[24;32;48] ->YZ2 pins.
Proof.
intros Off off tab In.
assert(H:List.In off[24;32;48])by(rewrite <-Off;exact(in_map fst pins(off,tab)In)).
destruct H as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma YdL8 {F}(en:state 64 F)bs pl rows n bo arr tx log builder hp cell pins:
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs<=w2n tx ->YZ2 pins ->
(forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab) ->
forall a,YD5 tx cell pins a ->w2n cell<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr Low High Order Offsets Slots a Pin.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct Pin as[->|[->|(off & tab & Pin & Sel)]];[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
pose proof(Offsets off tab Pin)as Row.
pose proof(Ydc3 off Row)as Off.
destruct Sel as[->| ->];[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
apply in_map_iff in Row as(spec & <- & Member).
destruct(Ybg en tx _ _ spec T Member)as(pre & peer & post & Eq & (_ & Field) & _).
rewrite(Slots _ _ Pin)in Field;injection Field as Addr.
assert(I:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer I)as(Ready & Apart).
assert(Head:YV peer(Yv peer)88)by(left;auto).
pose proof(proj2(Yc1 en hp peer _ _ Ready Head))as Bound.
assert(Prefix:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybp;right;right;right;right;right;auto).
specialize(Apart _ _ _ _ Prefix Head);unfold YS in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Base;rewrite <-Addr in *;rewrite Yq by(pose proof(w2n_lt hp);lia).
assert(88<=sourceBase)by(vm_compute;discriminate);lia.
Qed.
End QUa.

Module QjS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaym QLU Qbm QbI QaT Qa9 Qar Qbx Qa4 QZ Qaq QwO QaO.
Import QUa.
Open Scope N_scope.
Definition YLc(bs tx:word 64)(members:list table_instance)b len:=
(b=n2w 88 /\len=w2n bs+80-88) \/(b=tx /\len=72) \/
exists peer,List.In peer members /\YV peer b len.
Lemma YhRr {F}(s:state 64 F)bs tx cell pins old fresh hp owns:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
YZ2 pins ->YvD s tx pins ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,active_record_cells bs tx(old++fresh)a \/YD5 tx cell pins a ->
exists b len,YLc bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\YA b len a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group.
assert(Prefix:forall a,88<=w2n a ->w2n a+8<=w2n bs+80 ->
exists b len,YLc bs tx(old++fresh)b len /\88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\YA b len a).
{ intros a L R;exists(n2w 88),(w2n bs+80-88);split;[left;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Tx:forall a,YA tx 72 a ->exists b len,YLc bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\YA b len a).
{ intros a W;exists tx,72;split;[right;left;auto|split;[lia|split;[lia|exact(conj Fit W)]]]. }
assert(Peer:forall r b len a,List.In r(old++fresh) ->YV r b len ->YA b len a ->
exists base size,YLc bs tx(old++fresh)base size /\88<=w2n base /\24<=size /\w2n base+size<=w2n hp /\YA base size a).
{ intros r b len a In Seg W;destruct(proj1(proj1 Group r In))as(Base & Width & Wide & Content).
destruct(YgU s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
exists b,len;split;[right;right;exists r;auto|auto]. }
intros a[[B|[T|(r & b & len & R & Seg & Cell)]]|[->|[->|(off & tab & Pin & Sel)]]].
- apply Prefix;unfold YA in B;lia.
- exact(Tx a T).
- exact(Peer r b len a R Seg Cell).
- apply Prefix;lia.
- apply Tx;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Off off tab Pin)as Row.
pose proof(Ydc3 off Row)as Room.
destruct Sel as[->| ->].
+ apply Tx;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply in_map_iff in Row as(spec & <- & Inside).
destruct(Ybg s tx _ _ spec Rows Inside)as(xs & r & ys & Seq & (_ & Field) & _).
rewrite(proj2(proj1(Pins _ _ Pin)))in Field;injection Field as Eq;subst tab.
assert(R:List.In r(old++fresh))by(apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YV r(Yv r)88)by(left;auto).
apply(Peer r(Yv r)88 _ R Seg);unfold YA.
pose proof(Yc1 s hp r _ _(proj1(proj1 Group r R))Seg);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.




Lemma Yk7v {F}(s:state 64 F)bs tx cell pins old fresh hp owns h r:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
YZ2 pins ->YvD s tx pins ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
w2n hp<=w2n h ->Yat(YLc bs tx(old++fresh))r ->
forall a,active_record_cells bs tx(old++fresh)a \/YD5 tx cell pins a ->YaKM h r a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group Grow Frame a Owned.
destruct(YhRr s bs tx cell pins old fresh hp owns Low Prior Before Fit Off Pins Rows Group a Owned)
as(b & len & Region & L & Size & End & Cell).
exists b,len;split;[exact L|split;[exact Size|split;[lia|split;[exact(proj1(YeZ _ _)Frame b len Region)|exact Cell]]]].
Qed.
End QjS.

Module Qbwg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaym QLU Qbm QbI QaT Qa9 Qar Qbx Qa4 QZ Qaq QwO QaO.
Open Scope N_scope.
Import Parameters.
Import Qas.
Import Qeb QeB QaG QbM Qbn QjS Qe0 Qk2 Qdk.
Theorem Yjcp {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf Yvp ->
YdC s hp(Ybp bs pl rows n log bo arr(BuilderArena builder)hp)members ->
exists r,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) /\
Yas r=28 /\w2n builder<=w2n(Yv r) /\Yay s hp r /\Yat(YLc bs hp members)r /\
Yat(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
set(spec:=Build_builder_table(strlit "bal_idx_accts")28 32).
destruct(builder_table_at s builder buf Yvp spec Tables ltac:(right;left;reflexivity))
as(tab & last & Name & Lo & Bounds & Empty).
destruct(YaNF s tab last(Build_record_table 0 28 32 32)ltac:(lia)
ltac:(split;[change(YkQ 28);unfold YkQ;tauto|split;[vm_compute;discriminate|reflexivity]])Empty)
as(r & Addr & Size & Stride & Ready).
pose proof Ready as(Base & Width & Wide & Content).
assert(Span:forall b len,YV r b len ->w2n tab<=w2n b /\w2n b+len<=w2n last).
{ intros b len Seg;rewrite <-Addr;exact(Yc1 s last r b len Ready Seg). }
exists r;split;[rewrite Addr;exact Name|split;[exact Size|split;[rewrite Addr;lia|split]]].
- split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr s s last hp _ _ _(table_lanes r)_ Content
ltac:(lia)Width eq_refl eq_refl eq_refl _);reflexivity.
- assert(Slab:Ybp bs pl rows n log bo arr(BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold Ybp;cbn[Ypo YoM];tauto).
split.
+ intros b len c k Own Seg;destruct(Span c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
* left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
* right;lia.
* destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold YS in *;lia.
+ intros b len c k(-> & ->)Seg;right;specialize(Span c k Seg);lia.
Qed.
End Qbwg.

Module QhW.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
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
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbn.
Import Qmu Qbwg QjS Qbx QbM.
Import alignment.
Definition YGz {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log buf items r,Yo s hp /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n hp /\
List.Forall2(YaP s bs)(block_rows++[YaC])items /\
YdC s hp(YB9 bs pl rows n log bo arr buf)items /\List.NoDup(map Yv items) /\
(forall b len,YB9 bs pl rows n log bo arr buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) /\Yas r=28 /\w2n arr+128<=w2n(Yv r) /\
Yay s hp r /\Yat(YLc bs hp items)r /\Yat(fun b len=>b=buf /\len=64)r.
Theorem YgFS {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->YTn s(w2n arr+128) ->
YEJ s bs pl rows n bo arr ->YGz s bs pl rows n bo arr.
Proof.
intros Low Before(lo & key & stop & _ & _ & Align & _ & Name & _) (hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
rewrite Buf in Name;injection Name as <-.
destruct(Yjcp s bs pl rows n log bo arr builder hp buf items Low ltac:(lia)Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
pose proof(YcJ0 s Yvp buf builder Tables)as B.
exists hp,log,buf,items,r;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Align|split;[lia|split;[exact Fit|split;[exact Bl|]]]]]]].
split;[exact(Yh6V s bs pl rows n log bo arr builder hp buf items B Fit Gr)|split;[exact ND|split;[|exact(conj Index(conj Width(conj(N.le_trans _ _ _ Start Order)(conj Ready(conj Apart Scratch)))))]]].
intros b len Own;destruct(YfxH bs pl rows n log bo arr builder hp buf B Fit b len Own)
as[(base & size & Cover & L & R & Min)|Same];[specialize(Bounds _ _ Cover);lia|exact(Bounds _ _ Same)].
Qed.
End QhW.

Module Qcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaym QLU Qbm QbI QaT Qa9 Qar Qbx Qa4 QZ Qaq QwO QaO.
Open Scope N_scope.
Import Parameters.
Import Qeb QeB QaG QbM Qbn QjS Qe0 Qk2 Qdk.
Import QbW.
Lemma YaO {F}(s:state 64 F)hp r:
Yay s hp r ->Ybb s hp r.
Proof.
intros(L & W & S & C);exact(conj L(conj W(conj S(YJM _ _ _ _ _ _ C)))).
Qed.
Lemma Yt9 {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(YaP s base)specs xs ->List.Forall2(YaP s base)specs ys ->
(forall r,List.In r xs ->Yay s hp r) ->(forall r,List.In r ys ->Yay s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaP s base spec ?peer|-_=>
assert(E:r=peer)by(apply(Ya6 s hp top r peer
(YaO s hp r(Rx r(or_introl eq_refl)))
(YaO s top peer(Ry peer(or_introl eq_refl))));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma Ypk {F}(s:state 64 F)hp top bs tx bspec tspec old fresh xs ys owns frame:
List.Forall2(YaP s bs)bspec old ->List.Forall2(YaP s tx)tspec fresh ->
YdC s hp owns(old++fresh) ->
List.Forall2(YaP s bs)bspec xs ->List.Forall2(YaP s tx)tspec ys ->
YdC s top frame(xs++ys) ->old=xs /\fresh=ys.
Proof.
intros B T G B' T' G';split.
- refine(Yt9 s hp top bs _ old xs B B' _ _);intros q In.
+ exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In)))).
+ exact(proj1(proj1 G' q(in_or_app _ _ _(or_introl In)))).
- refine(Yt9 s hp top tx _ fresh ys T T' _ _);intros q In.
+ exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In)))).
+ exact(proj1(proj1 G' q(in_or_app _ _ _(or_intror In)))).
Qed.
End Qcb.

Module Q9o.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaI QaG Qar Qaq Qa4.
Open Scope N_scope.

Definition YnP {F}(s:state 64 F)cap bo out bs r:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yaj s bs 72(Yv r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\Ybb s cap r /\Qar.table_stride r=24 /\
(let ar:=table_arrays_at r in Ynz bo 72(Yv r)(array_keys ar)(array_nodes ar)(array_order ar)(YcT ar)(Qar.table_stride r)) /\
(bs+n2w 72)%w<>(out+n2w 40)%w /\
forall b n a,YV r b n ->YA b n a ->a<>(out+n2w 40)%w.
End Q9o.

Module QaDK.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Q9o QaG QZ Qar Qaq QaI QY Qa4 Qh6 Qad.
Open Scope N_scope.

Theorem Yd3L {F}(s t:state 64 F)cap hp bs bo out r q:
YnP s cap bo out bs r ->Ybb t hp q ->
Yv q=Yv r ->table_stride q=table_stride r ->w2n cap<=w2n hp ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
Yaj t bs 72(Yv r) ->w2n bo+72<=w2n cap ->w2n out+48<=w2n cap ->
(q=r \/w2n cap<=w2n(array_keys(table_arrays_at q))) ->YnP t hp bo out bs q.
Proof.
intros(Bs & _ & BL & BH & Lo & _ & Stride & Outside & Miss & Sep)New Address Width Grow Name Slot Bo Out Placement.
split;[now rewrite Name|split;[now rewrite Address|split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|split;[congruence|]]]]]]].
destruct Placement as[->|Keys];[auto|].
pose proof New as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((H & N & O) & Tk & Kn & _).
destruct Outside as(Header & _).
split.
- unfold Ynz;split;[now rewrite Address|].
unfold YS;repeat split;left;lia.
- split;[exact Miss|].
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]Cell.
+ eapply(Sep(Yv r)88 a);[left;auto|now rewrite <-Address].
+ unfold YA in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold YA in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold YA in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
Qed.
End QaDK.

Module QbXd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA8 QcG QcI Qdg Qd8.
Import QbJ Qawk QcN.
Definition YllV:list(exp 64):=[Var Local(strlit "key");Const(n2w 32);Var Local(strlit "h")].
Definition YcCx:=Call(Some(None,None))(strlit "keccak256")YllV.
Definition YfaY:=match find_binding(strlit "h")(Yh guestFn_ws_get_storage)with
|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YaR1(p:prog 64):=match p with Call(Some(None,None))f[Var Local k;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256") &&bool_decide(k=strlit "key") &&bool_decide(n=n2w 32) &&bool_decide(h=strlit "h")|_=>false end.
Definition YhbQ:=Seq YcCx YfaY.
Definition YdZB(p:prog 64):=match p with Seq a _=>YaR1 a|_=>false end.
Definition YfaX(p:prog 64):=match p with DecCall _ _ _ _ b=>YdZB b|_=>false end.
Example storage_hash_sources:Ypz YaR1 YhbQ /\Ypz YdZB(Ya63(strlit "h")32 YhbQ) /\
forallb(YaE YfaX Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example merge_heap_track:YBT Ybk=true.
Proof. vm_compute;reflexivity. Qed.
End QbXd.

Module QcWS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbJ Qct QaN Qae Qaa.
Import QcG Qlf QT.
Import Qabe Qad Q4I QfO.
Import Qaw QcL Qiq Qf9 QaW Qav Qg0 QaL.
Definition YkSR(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")|_=>false end.
End QcWS.

Module Qdoe.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbJ Qct QaN Qae Qaa.
Import QcG Qlf QT.
Import Qabe Qad Q4I QfO.
Import Qaw QcL Qiq Qf9 QaW Qav Qg0 QaL.
Import QbXd Qbjp QZ.
Definition YfjA(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq")|_=>false end.
Example witness_decoder_observed:forallb(YaE YfjA Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdoe.

Module Qdof.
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
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Import QanT Qei Qaq7 Qav QaB Qab.
Definition YfhF:prog 64:=Call None(strlit "trie_walk")[Var Local(strlit "root");Var Global YaD;Const(n2w 64)].
Example walk_keeps_cells:checked_frame_control YbSZ(frame_call(fun _=>false)8)YfhF=true.
Proof. vm_compute;reflexivity. Qed.
End Qdof.

Module QaO5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbJ Qct QaN Qae Qaa.
Import QcG Qlf QT.
Import Qabe Qad Q4I QfO.
Import Qaw QcL Qiq Qf9 QaW Qav Qg0 QaL.
Import QbXd Qbjp QZ.
Import Qdoe QXN.
Example storage_suffix_tracks_floor:YBT Yck=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydbn {F}(start suffix en t:state 64 F)cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yck suffix ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->88<=w2n a ->
reached Yck suffix(Yh guestFn_decode_witness_to_mpt)en ->
evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return rv),t) ->lower<=clock en ->
memory t a=memory en a.
Proof.
intros M B Root U P H Hi Old Low Here Run Time.
destruct(Yo8 YfjA Yck suffix en _(w2n cap)
witness_decoder_observed(YN _ _(proj1 M)_ _ Root)storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(hp & Ptr & Grow & Top).
pose proof(Yn _ _ _ _ _ _ Root Here)as At.
assert(A:Y7 en).
{ eapply(YkX YfjA start en(Yh guestFn_decode_witness_to_mpt)lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ps & Ord);pose proof(proj1 Ps)as L;rewrite Ptr in L;injection L as <-.
apply(Ycwy en t hp frame sp rv a(path_mapped _ _ _ _ M At)Ps Ord Run);[lia|].
intro Eq;apply(f_equal w2n)in Eq;change(w2n a=24)in Eq;lia.
Qed.

Import QcWS Qdof Qaq7 QaP Qbd Qbc Qat QanT Qei QaM Qbt QaL QCv.
Theorem YcCM {F}(start en t:state 64 F)a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_rlp_validate_items)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n a+8<=w2n Yy ->lower<=clock en ->
evaluate(Yh guestFn_rlp_validate_items,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros M B At U P Low Cut Run.
assert(A:Y7 en).
{ eapply(YkX YkSR start en(Yh guestFn_rlp_validate_items)lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ptr & Ord).
destruct(Yhms en t h frame sp rv(path_mapped _ _ _ _ M At)Ptr Ord Run)as(_ & (_ & _ & Cells) & _).
apply Cells;change(w2n a+8<=scratchStart)in Low;destruct Ord as(_ & _ & Floor & _);lia.
Qed.
Import extra.
Import Qbe Qcs QZ QbY QaC Qss QaB.
Lemma YcCL {F}(s t:state 64 F)buf a rv:
code s=Yi ->FLOOKUP(globals s)YNf=Some(ValWord buf) ->w2n buf+64<=w2n a ->
evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C K Low Run;pose proof(w2n_lt a)as Fit.
destruct(YaB(Call(Some(None,None))(strlit "key_to_nibbles")Ya00)YfhF s t rv eq_refl Run)as(u & Put & Walk).
pose proof(evaluate_code_invariant _ _ _ _ Put)as Cu.
assert(After:memory t a=memory u a).
{ exact(Ybo5 YfhF u(Yij a(memory u a)) (fun _=>false)8 _(eq_trans Cu C)ltac:(intros f vs b ls rt Bad;discriminate Bad)walk_keeps_cells u t rv(reached_root _ _)Walk eq_refl). }
rewrite After.
destruct(YbI _ _ _ _ _ Put Logic.I)as(vs & b & ls & rt & val & z & Args & Look & Done & _ & ->).
change(FLOOKUP(globals s)YNf=Some(ValWord buf))in K.
cbn[Ya00 extra.OPT_MMAP eval]in Args;rewrite K in Args;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[x|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Done with evaluate(_,?st)=_=>destruct(YbuY st z buf(n2w 32)val eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia)ltac:(change(w2n buf+64<=dimword 64);lia)Done)as(_ & Keep)end.
apply Keep;right;change(w2n buf+64<=w2n a);exact Low.
Qed.
End QaO5.

Module QaRL.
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
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qae QBn QbK QBt QvL Qai QbG Qww Qs1 Qtg.
Import QCb Q0y Qxi Qawk QjH Qci Qa8 Qaw QAc QaM Qbu QcL Qab Qdg QcI Qd8 QarF QcG.
Import QbJ QbXd QaxO QcWS QfO Qcg Q4I.
Import QaO5 QXN QA8.
Theorem YdaU {F}(start suffix u t:state 64 F)cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yck suffix ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall key,List.In key YyV ->Yhq start key) ->
Yo suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->
reached Yck suffix decoder_body u ->evaluate(decoder_body,u)=(Some(panSem.Return rv),t) ->lower<=clock u ->
memory t a=memory u a.
Proof.
intros M B Root U P Constants Hp Hi Old At Run Cut.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Floor:YjF(Ykk(w2n cap))suffix)by(exists cap;split;[exact Hp|lia]).
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(Ygb YckF(fun _=>false)YdqX Decl Parents Yck suffix u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
assert(Mat:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
assert(Fresh:exists dst,Ya v(strlit "a")dst /\w2n cap<=w2n dst /\w2n dst+56<=w2n Yy).
{ apply(YdVt Yck suffix v(w2n cap)Yvd decode_tail(strlit "a")56 YGl Ybqc YbXk);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj2 decode_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & A & Low & End).
pose proof(YgOt v args _ ls rt dst(YN _ _ C _ _ Visit)A Here Enter)as Name.
pose proof Enter as(vs & Args & Look & Tick).
assert(Arenas:Y7 v).
{ refine(YkX YGl start v Yvd lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl All _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- change(lower<=clock v-1)in Cut;lia. }
destruct Arenas as(h & f & sc & Ps & O).
destruct(Yo8 YGl Yck suffix v Yvd _ decoder_call_allocations C storage_suffix_tracks_floor Floor Visit eq_refl)as(hp & Heap & Above & Top).
pose proof(proj1 Ps)as Ph;rewrite Heap in Ph;injection Ph as <-.
refine(YeMh start v t Yvd args decoder_body ls rt rv a dst M B All Here Enter Constants Name ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Run).
exists hp,f,sc;split;[exact Ps|split;[exact O|lia]].
Qed.
End QaRL.

Module QcEE.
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
Import QT QN QJ Qaf Qao Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ Qbt QU QaL Qg0 QaU QbB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBp Qawk QjH Qjr Qah Qdv Qdg QcI Qct.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QbXd Qvd QdF QCv.
Definition YgNM f:=existsb(fun k=>bool_decide(f=k))(map strlit["_decode_step";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"compact_to_nibbles";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"_decode_witness_node";"_rlp_validate_items_body";"alloc";"bswap64";"decode_account_from_leaf";"decode_witness_to_mpt";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_from_be";"ws_account_leaf";"ws_get_account_optional";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]).
Definition YeNF(p:prog 64):=match p with Call _ f _ |DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256") && negb(hash_site p ||YaR1 p)|_=>false end.
Example reader_hash_entries:forallb(YaE YeNF YgNM)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Lemma YgNL {F} root(en caller:state 64 F)site args:code en=Yi ->
excludes_site YeNF YgNM root=true ->reached root en site caller ->
YJ site(strlit "keccak256")args ->hash_site site=true \/YaR1 site=true.
Proof.
intros C Check At Here;pose proof(YaT _ _ reader_hash_entries _ _ _ _ C Check At)as Good.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];
lazymatch type of Good with YeNF ?p=false =>change(negb(hash_site p ||YaR1 p)=false)in Good end;apply Bool.negb_false_iff in Good;apply Bool.orb_true_iff;exact Good.
Qed.
End QcEE.

Module QcrR.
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
Import QT QN QJ Qaf Qao Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ Qbt QU QaL Qg0 QaU QbB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBp Qawk QjH Qjr Qah Qdv Qdg QcI Qct.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QbXd QCv.
Definition YeW3(key:mlstring)(n:N):list(exp 64):=[Var Local key;Const(n2w n);Var Local(strlit "h")].
End QcrR.

Module QcWT.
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
Import QT QN QJ Qaf Qao Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ Qbt QU QaL Qg0 QaU QbB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBp Qawk QjH Qjr Qah Qdv Qdg QcI Qct.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QbXd Qvd QdF.
Import QaN Qai QbG Qci Qa8 QcEE QcrR QCv QbJ Q4I.
Lemma YfU5 p:YaR1 p=true ->p=YcCx.
Proof.
destruct p;try discriminate 1;unfold YaR1;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & O);apply bool_decide_spec in F,A,N,O;subst;reflexivity.
Qed.
End QcWT.

Module QaQs.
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
Import QT QN QJ Qaf Qao Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ Qbt QU QaL Qg0 QaU QbB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBp Qawk QjH Qjr Qah Qdv Qdg QcI Qct.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QbXd QCv.
Import QcWT QcEE QcrR QXN QaO5 Qxk Qax Qbi Qjr QbY Qau QhQ Qpq Qjv.
Example early_storage_hash_exclusion:forallb(YaE YaR1 YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8F {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YaR1 YIr a=true ->YaR1 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_storage_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yg81 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YaR1 p=true ->reached QG.entry_call s p u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8F Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8F Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8F YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Lemma Yc39 {F}(caller t:state 64 F)key n dst a ls rt ret:
code caller=Yi ->n<2^64 ->Ya caller(strlit "h")dst ->w2n a+8<=w2n dst ->w2n dst+32<=w2n Yy ->
w2n YF<=w2n a ->YbY caller Yc3 Yc2 YF ->QJ.entry_call caller(strlit "keccak256")(YeW3 key n)Yt1 ls rt ->
evaluate(Yt1,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
memory t a=memory(set_locals ls(dec_clock caller))a.
Proof.
intros C Len Out Low End Floor(St & Pad & As_ & Ap & Rs & Rp)(vs & A & L & Tick)Run.
cbn[YeW3 extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)key)as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Yazs entry t Yc3 Yc2 dst n ret
C St Pad eq_refl eq_refl Len As_ Ap
ltac:(pose proof(w2n_lt YF);lia)ltac:(pose proof(w2n_lt YF);lia)
ltac:(pose proof(w2n_lt Yy);lia)Run(Yij a(memory entry a)))end.
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Ydbo {F}(start suffix u t:state 64 F)cap a rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yck suffix ->
Yo suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->w2n YF<=w2n a ->
reached Yck suffix Yt1 u ->evaluate(Yt1,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Floor:YjF(Ykk(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(Ygb Ycbu(fun _=>false)Ydaj Decl Parents Yck suffix u Yt1 C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
pose proof(YN _ _ C _ _ Visit)as Cc.
destruct(YgNL Yck suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply Yduc in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n Yy).
{ apply(YdVt Yck suffix caller(w2n cap)YI0 hash_tail(strlit "h")32 hash_site Yb0g YbHE);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(Yc39 caller t(strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(YbQs start caller YI0 M B eq_refl All)Enter Run).
- apply YfU5 in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n Yy).
{ apply(YdVt Yck suffix caller(w2n cap)YcCx YfaY(strlit "h")32 YaR1 YdZB YfaX);
first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(Yc39 caller t(strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(Yg81 start caller YcCx M B eq_refl All)Enter Run).
Qed.
End QaQs.

Module QaMP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QaC QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qjb QXN.
Import Qanc QDf QbhO Qch QbB Qh3 QU Qaa Qbi.
Import extra.
Definition YhSN:=Eval vm_compute in grow_preparation 18[strlit "htab_get";strlit "decode_witness_to_mpt";strlit "htab_set"].
Definition Yaz4 f:=existsb(fun k=>bool_decide(f=k))YhSN.
Definition YboC(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YJk f|_=>false end.
Definition cache_operand(args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "t")|_=>false end.
Definition YebF(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>YJk f &&negb(cache_operand args)|_=>false end.
Definition YcKr:=match Yh guestFn_ws_storage_trie with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition Ychn:=(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 32)]):exp 64).
Example cache_operands_checked:
forallb(YaE YboC Yaz4)(functions guestAst)=true /\
forallb(YaE YebF Yaz4)(functions guestAst)=true /\
excludes_site YebF Yaz4 Yvb=true /\local_path_check(strlit "t")Yaz4 YcKr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yg2u {F}(cache en:state 64 F):
code cache=Yi ->reached Yvb cache(Yh guestFn_htab_set)en ->
exists tab key value,eval cache Ychn=Some(ValWord tab) /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")value.
Proof.
intros Code Path.
destruct setter_incoming_checked as[Decl Parent].
destruct(Ygb YF5(fun _=>false)YJk Decl Parent Yvb cache en(Yh guestFn_htab_set)
Code eq_refl eq_refl Path eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & Tick) & ->)]);[discriminate|].
unfold YJk in Name;apply bool_decide_spec in Name;subst fn.
destruct cache_operands_checked as(NoWriter & Safe & Root & Locals).
pose proof(YaT _ _ Safe _ _ _ _ Code Root Site)as Ok.
assert(Mark:YboC site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Arg:cache_operand args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
cbn[YebF YJk]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(YN _ _ Code _ _ Site)in Lookup.
destruct(YYK _ _ _ Lookup)as(tab & key & value & -> & T & K & V).
assert(Bound:Ya caller(strlit "t")tab).
{ destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[cache_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E. }
exists tab,key,value;split;[|auto].
destruct(Ya5 _ _ _ _ Site)as[(<- & _)|(part & st & Step & Rest)];[discriminate Mark|].
change(child_run(Dec(strlit "t")One Ychn YcKr)cache part st)in Step;inversion Step;subst.
pose proof(YaAe YboC Yaz4(strlit "t")YcKr(set_var(strlit "t")val cache)NoWriter Code Locals site caller Rest Mark)as Same.
unfold Ya in Bound;rewrite Same in Bound;cbn[set_var set_locals locals]in Bound;rewrite FLOOKUP_UPDATE in Bound;injection Bound as <-;assumption.
Qed.

Theorem Yda0 {F}(s t:state 64 F):
code s=Yi ->reached Yck s(Yh guestFn_htab_set)t ->
exists cache tab key value,reached Yck s Yvb cache /\
eval cache Ychn=Some(ValWord tab) /\Ya t(strlit "t")tab /\Ya t(strlit "key")key /\Ya t(strlit "value")value.
Proof.
intros C At.
destruct(Yhbs s t C At)as(cache & EnterCache & Path).
destruct(Yg2u cache t(YN _ _ C _ _ EnterCache)Path)
as(tab & key & value & Read & T & K & V).
exists cache,tab,key,value;exact(conj EnterCache(conj Read(conj T(conj K V)))).
Qed.
End QaMP.

Module QaRM.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr QapV.
Import Qazj QM0 Qbs Qab.
Import QanT Qei Qvd QdF Qo2 Qbw.
Definition YbfZ(f:funname):=existsb(fun k=>bool_decide(f=k))
(map strlit["htab_set";"decode_account_from_leaf";"trie_lookup";"keccak256";"decode_witness_to_mpt";"rlp_validate_items"]).
End QaRM.

Module QasJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Q9o QaL Qar Qaq QZ Qk2 QQ QaS QbJ QaG ProtectedGlobal QaCc Qbf QaI QY QT Qah.
Import Ast.
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).
Open Scope N_scope.


Import QJ QU Qad.
Definition YD7 bs r b n:Prop:=(b=bs /\n=80) \/YV r b n.
End QasJ.

Module Qamo.
Import Qbn Q9b QaA Qaq.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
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
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QcP.
Import Qbf QaG Qc8.
Import Q9o QeE Qcd Qjc QaDK.
Import QaRL QaO5 QaQs QXN QaMP Qanc QaRM QasJ QanT Qei QdF Qh3 QQ Qmy Qd8 QcI Qdg QcG QhQ QG Qac QbD QaL Qlf QfO QbK Qs1.
Local Abbreviation body:=Yck.
Local Abbreviation setter:=(Yh guestFn_htab_set).

Definition YDG {F}(suffix:state 64 F)regions:=
forall origin en tab,reached body suffix Yvb origin ->eval origin Ychn=Some(ValWord tab) ->
reached body suffix setter en ->Ya en(strlit "t")tab ->
exists hp cache,Yo en hp /\Yv cache=tab /\Ybb en hp cache /\Yat regions cache.

Theorem storage_suffix_word input ctxt s0 k sys s t rv bs cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n YF<=w2n bs ->w2n bs<=w2n a ->
(exists b n,regions b n /\YA b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
YDG s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low(b & n & Region & Cell & BL & Size & Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(Ybo5 body s(Yij a(memory s a))YbfZ 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(YwH _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold YbfZ in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Yda0 s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(Yo8 YaLs body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(YjU en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YeZ _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(YdaU start s en z cap a lower val M Base Root U P(YZB _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
destruct(Yac9 input ctxt s0 k sys _ en D Sys(Yn _ _ _ _ _ _ At Here))as(owner & nib & B & N & Order).
rewrite(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init)body s _ en C eq_refl Here)),Bs in B;injection B as <-.
exact(YcCL en z nib a val(YN _ _ C _ _ Here)N ltac:(lia)Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ydbo start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ydbn start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(YcCM start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qamo.
