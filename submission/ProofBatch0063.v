From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0037 ProofBatch0003 ProofBatch0002 ProofBatch0006 ProofBatch0010 ProofBatch0023 ProofBatch0007 ProofBatch0022 ProofBatch0045 ProofBatch0032 ProofBatch0012 ProofBatch0001 ProofBatch0046 ProofBatch0018 ProofBatch0055 ProofBatch0021 ProofBatch0014 ProofBatch0036 ProofBatch0025 ProofBatch0013 ProofBatch0054 ProofBatch0024 ProofBatch0043 ProofBatch0011 ProofBatch0057 ProofBatch0058 ProofBatch0047 ProofBatch0035 ProofBatch0056 ProofBatch0040 ProofBatch0005 ProofBatch0062 ProofBatch0039 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0034 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0053 ProofBatch0020 ProofBatch0044 ProofBatch0041 ProofBatch0026 ProofBatch0009 ProofBatch0060 ProofBatch0008 ProofBatch0019 ProofBatch0061 ProofBatch0059.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From InitE.Baseline Require Submission.
Module Qak5.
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
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qax Qer.
Import alignment.
Import Qac QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QMs QaM Qhl QaT Qat Qad Qa9 Qby Qr7 Qbe Qap Qbf QKr QDc QaeG Qf8 QDV Qak4.
Theorem YddF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first orig ret:let P:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in mapped s ->Ya s(strlit "addr")orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t/\YddA t bs tx ret.
Proof.
intros P M Original High Fit Run Code.
assert(Transfer:forall x y:state 64 F,Yj y=Yj x ->P x/\YddA x bs tx ret ->P y/\YddA y bs tx ret).
{ intros x y E(Px&Key);split;[eapply YiX;[exact Px|exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]|exact(YddB x y _ _ _ Key(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))]. }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoZ _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Transfer last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdFN,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(YiX z y _ _ _ _ _ _ _ _ _ _ _ _ Pz Ec D B)).
apply(Transfer fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(YiX y gate _ _ _ _ _ _ _ _ _ _ _ _ Py eq_refl eq_refl eq_refl)).
change(evaluate(Seq YQv YdFO,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQv,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-.
pose proof(YdJ _(Yb3 12)YQv(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
split;[exact(YiX gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)|].
assert(Kg:Ya gate(strlit "addr")orig)by(unfold gate,mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Original).
change(evaluate(If(Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(YdFS 0(strlit "addr")0))panLang.Skip,gate)=(Some(panSem.Return ret),after))in Guard.
destruct(proj2(YdFU _ _ _ _ _ _ _ Guard)ret eq_refl)as(w&W&E).
unfold Ya in Kg;rewrite Kg in W;injection W as<-;exists 0,orig,0;split;[exact E|left;auto].
- pose proof(YdJ _(Yb3 12)YQv(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
pose proof(YiX gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)as Pa.
pose proof(YI _ _ _ _ Guard Mg)as Ma.
rewrite cost_buffer_shape in Decision.
destruct(YddE after fin(strlit "da")YdFQ YdFP bs pl rows n bo arr tx log builder msg fence first ret Pa Ma Decision)as(hp&u&out&Hp&Key&Pu&Ku&Site&Q&Eq).
apply(Transfer out fin Eq);pose proof(path_mapped _ _ _ _ Ma Site)as Mu.
pose proof(YdJ _(Yb3 12)YdFP(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)as EndData.
pose proof(evaluate_invariants _ _ _ _ Q)as(Dq&_&Bq&_).
split;[exact(YiX u out _ _ _ _ _ _ _ _ _ _ _ _ Pu EndData Dq Bq)|].
destruct(YdFW u out hp ret Key Q)as(fee&E);exists 1,hp,fee;exact(conj E(YC6 u out _ _ _ Ku EndData Dq Bq)).
Qed.
End Qak5.
Module Qak6.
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
Import QQ QY QgW QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qap Qak5 QDV Qf8 QDc.
Theorem YddG input ctxt s0 k sys s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YjG s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->let P:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in P s ->Yaj bs tx ->Ya s(strlit "addr")addr ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->evaluate(YjG,s)=(Some(panSem.Return ret),t) ->P t/\YddA t bs tx ret.
Proof.
intros D start Sys Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
apply(YddF s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached YjG s(Yh guestFn_ext_code_of)u).
{ change YjG with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
apply(YdcF input ctxt s0 k sys u z lower addr val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Site Reach)U P Time Floor).
- exact(YiX s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl).
- exact Order.
- reflexivity.
- left;auto.
- exact Call.
Qed.
End Qak6.
Module Qak7.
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
Import Qajh Qf8.
Theorem YddH {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yet s bs tx key ->evaluate(delegation_charge,s)=(None,t) ->Ready t/\Yet t bs tx key.
Proof.
intros M Fr Live Ready Ix Key E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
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
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Rest) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(YdcG s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H Gl D B).
intros addr Bound;apply Mem;intros i In Eq;rewrite Eq in Bound.
destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct In as[<-|[<-|[]]];rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qak7.
Module Qak8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qbh Qa9 QcU QaD Qaj4 Qul QlN QcF Qs2 QsA Qfu Qbi Qgo Qbm QajJ QRs QRI QUw.
Theorem YddI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab addr key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Ydaz true s tx addr ->Y1z s bs addr ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ydaz true t tx addr/\Y1z t bs addr.
Proof.
intros Tables Acc Block Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&BsRows&TxRows&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Field) &_);change(Yl s msg 152=Word(Yo r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Carry:forall base bytes off q,YS bs pl rows n bo arr tx log builder fence first base bytes ->off+8<=bytes ->List.In q(old++fresh) ->Yan s base off(Yo q) ->YaT s hp q ->Ydal hp q addr ->Yan t base off(Yo q) /\YaT t stop q/\Ydal stop q addr).
{ intros base bytes off q Own Fit Iq(D&Cell)Row Pos;split.
- destruct(Bounds base bytes Own)as(L&N&End);split;[now rewrite Dom|unfold Yl in*].
rewrite(W base bytes _ L N End(proj1(YfV _ _)Away _ _ Own));[exact Cell|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(Ydas _ _ _ _(proj1 Span)Pos)].
apply(YrR t hp stop q(proj1 Span));apply(Yfc s t _ _ Row Dom Byte).
assert(Ne:Yo r<>Yo q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq.
apply(List.NoDup_remove_2(map Yo(old++fresh))(map Yo siblings)(Yo r)ND).
apply in_or_app;left;rewrite Eq;now apply in_map. }
pose proof(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)as Sep.
intros base' len a Seg C;pose proof Row as((Lo&Wi&Str&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Lo Str base' len Seg)as(L&N&End).
exact(W base' len a L N End(proj1(YfV _ _)Sep _ _ Seg)C). }
assert(Find:forall base rs items row q, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaU s base)rs items ->List.In row rs ->YaT s hp q ->Yan s base(record_offset row)(Yo q) ->List.In q(old++fresh)).
{ intros base rs items row q Side Bind Member Row QS.
destruct(Ybv s base rs items row Bind Member)as(pre&actual&post&Eq& ((_&Sc) &_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
congruence. }
split.
- destruct Acc as(h&q&Ptr&S&R&Size&Pos);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Find tx tx_rows fresh(Build_record_table 8 20 24 32)q(fun i I=>in_or_app _ _ _(or_intror I))TxRows(or_introl eq_refl)R S)as I.
destruct(Carry tx 72 8 q ltac:(left;right;auto)ltac:(lia)I S R Pos)as(S' &R' &P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
- destruct Block as(h&q&Ptr&S&R&Size&Pos);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
pose proof(Find bs _ old YaL q(fun i I=>in_or_app _ _ _(or_introl I))BsRows Member R S)as I.
destruct(Carry bs 80 72 q ltac:(left;left;left;auto)ltac:(lia)I S R Pos)as(S' &R' &P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
Qed.
End Qak8.
Module QR6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qbh Qa9 QaD Qaj4 Qul QcF Qs2 QsA Qbi Qbm QRI QUw Qgo Qec.
Theorem YddJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb0 t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yl s msg 152=Word(Yo r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfV _ _)Away base len Own));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaU s base)rs items ->List.In rw rs ->Yan s base(record_offset rw)(Yo q) ->List.In q(old++fresh) /\Yaw q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybv s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q(old++fresh) /\Yaw q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaL _ old bs ltac:(intros;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yo r<>Yo q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yo(old++fresh))(map Yo siblings)(Yo r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfV _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
Qed.
End QR6.
Module Qak9.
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
Import QU QQ QZ Qjf Qc9 Qap Qa2 Qpy Qa7 QJ QaM Qbr.
Import alignment.
Import Qbv Qco QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa9.
Import Qab QMs QaM QKr Qqq Qhl QaT Qat Qbj QaB QCk QaeB QRs QRI Qaz Qf8 QR6 QRH Qul Qec Qak8.
Theorem YddK {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Ygs s child rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yet s bs tx addr ->Ya s(strlit "addr")addr ->YdF8 s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Ready t/\Yet t bs tx addr.
Proof.
intros Fr Root M Live Ready(R&Cache&Idx)Mode Addr Supported Run.
pose proof(YdF9 s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_&_&_&_&a0&b0&Rt&_).
set(tab:=load_table(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycr s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybx s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygs en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ype s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yl en msg 152=Word tab)by(change(Yl s msg 152=Word tab);change(load_table(memory s)child 168=load_table(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybx).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
pose proof(YdaI en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yx2 s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(YddJ en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(Yek s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
split;[exact(conj Rt(conj(Yx2 fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(Yek fin t _ _ FrT Ifin)))|].
destruct Mode as[High|(Acc&Block)];[now left|right].
destruct(YddI en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YJS true s en _ _ eq_refl Acc) (YDU s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af&Bf).
exact(conj(YJS true fin t _ _ FrT Af)(YDU fin t _ _ FrT Bf)).
Qed.
End Qak9.
Module Q8Y.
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
Import Qab Qaj QMs QaM Qqq QKr QCO Q1c QGG Qbj Q34 Qae9 Qa7 Q6n Q0X Qf8 QDV Qak7 Qak9.
Lemma YddL {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yet s bs tx key ->Ya s(strlit "code_address")key ->YyJ s(load_table(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Ready t/\Yet t bs tx key.
Proof.
intros M Fr Root Live Ready Ix Mode Word Key E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YddK en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(Ype s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)(YC6 s en _ _ _ Mode eq_refl eq_refl eq_refl)Addr ltac:(right;right;exists key;auto)Run)as(Iz&Kz).
split;[eapply YiX;[exact Iz|exact(f_equal(@Yx _)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)]|exact(YC6 z t _ _ _ Kz(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame))].
Qed.
Theorem YddM {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->YddA s bs tx ret ->YdFX s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YW0,s)=(None,t) ->Ready t/\YddA t bs tx ret/\locals t=locals s.
Proof.
intros M Fr Root Geo Live Ready Ix(flag&addr&num&Shape&Mode)Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;split;[exact Ix|split;[exists flag,addr,num;auto|reflexivity]].
- pose proof(Project key fee R)as Word;rewrite R in Shape;injection Shape as _ Addr _;subst addr;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFZ s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
destruct(YddH s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Live Ix Mode C)as(Im&Km).
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
destruct(YddL mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm Im Km Wm At E)as(It&Kt).
split;[exact It|split;[exists 1,key,fee;auto|]].
destruct(Ydh mid t None _ _ E)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);exact(eq_trans Names L).
Qed.
End Q8Y.
Module QakA.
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
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO Q1c Qa7 Q0X.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq YW0 rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
End QakA.
Module Q8J.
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
Import QaX QaT QhI QbY Qab Qat QfS Qa9 Qap Qa2 Qpy Qa7 QMs QKr QCO Q1c.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QIP.
Definition YddN(rest:prog 64):=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "code_address")]rest.
Definition YddO op:=match YdFf op with DecCall _ _ _ _ rest=>rest|_=>panLang.Skip end.
Lemma YddP op:op=244 \/op=250 ->YdFf op=YddN(YddO op).
Proof. intros[->| ->];reflexivity. Qed.
End Q8J.
Module QakB.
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
Import QQ QZ Qap Qa2 Qpy QaO QaK Qa7 QJ QaM.
Import alignment.
Import Qaf QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM Qqq QJp QKr Qbf.
Import QCO Q1c QLg Q8t QIP QaO QaK Qcf Qa7 QaG QdU QbD.
Definition buffer_setup_leaf(p:prog 64):=(match p with panLang.Store a e=>YwN[64;72;184]a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p||match p with|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdFd(YhS op)) |DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(YhS op)(YdFf op)) |_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=YdFd(YhS op) \/p=price_and_warm(YhS op)(YdFf op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)YdFG(Yo5 op)=true/\ keeps_operand_on_descent(YhS op)(buffer_warm_leaf op)(Yo5 op)=true/\ fallthrough_check buffer_setup_leaf YdFG(YdFf op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Lemma YddQ {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->YdEK(Yo5 op)s(fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad u ev)q.
Proof.
intros M Fr Root Order Q x y R(Px&B)Run.
assert(Ex:YF x ev)by exact(proj1(proj1(proj2(proj2 Px)))).
split.
{ refine(YdFH op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order _ x y R Px Run).
unfold YdEO;apply orb_true_iff in Q as[Store|Read];apply orb_true_iff;[left|now right].
destruct q;try discriminate Store;unfold YwN in*;destruct(frame_offset _)as[w|];try discriminate Store.
apply andb_true_iff in Store as[I S];apply andb_true_iff;split;[|exact S];cbn[existsb]in I|- *;repeat rewrite orb_true_iff in*;tauto. }
apply orb_true_iff in Q as[Store|Read].
+destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) =_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ x ev dst v Store Ex A V)as(i&scalar&J& -> & ->);apply(YjP x y ev);[rewrite(proj2(Ybr _ _ _ _ Run));reflexivity|intros j I;unfold Yl;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro Bad;apply YdI in Bad;unfold Yn8 in I;cbn in J;change(dimword 64)with 18446744073709551616 in*;intuition lia|exact B].
+exact(Yem x y ev(YdJ _(Yb3 5)q Read x y None(YN _ _(proj1 M)_ _ R)Run)B).
Qed.
End QakB.
Module QakC.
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
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr QaeB.
Import QGG Qbj Qa7 QCO Q1c QIP QbD QdU Qajw.
Lemma YddR {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s name(ev+n2w 240)%w ->evaluate(YdFd name,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root P Live Word E Buf;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:P en)by exact(Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(Yem z t ev(f_equal(@Yx _)Frame)).
exact(Ydcn en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen(YdFA en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)Run Buf).
Qed.
End QakC.
Module QakD.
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
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr Qcf Qaq QCO.
Import Qav Qpy Qxa Q1c Qbf.
Definition YddS(p:prog 64):=(match p with panLang.Store a e=>YwN[184]a e|_=>false end) ||arithmetic_read_only(arithmetic_reader 5)p.
Definition YddT f:=Ydz(List.map strlit["charge_gas";"extend_memory_cost2";"warm_address";"calculate_delegation_cost";"ext_code_of"])f||arithmetic_reader 12 f.
Fixpoint YddU(p:prog 64):bool:=if excludes_site YSP YdG4 p then true else negb(YSP p) &&match p with|Seq a b=>YddU a&&YddU b&& (excludes_site YSP YdG4 b||fallthrough_check YddS YddT a) |If _ a b=>YddU a&&YddU b|Dec _ _ _ b=>YddU b|DecCall _ _ f _ b=>YdG4 f&&YddT f&&YddU b|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "extend_memory") |_=>false end.
Section Transfer.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis leaves:forall q,YddS q=true ->YdEK root start P q.
Hypothesis calls:forall q f args,YddT f=true ->YJ q f args ->YdEL root start P q f args.
End Transfer.
End QakD.
Module QakE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qax Qpy QvR Qaj Qbf Qap.
Local Opaque Yi evaluate.
Lemma YddV {F}(s t:state 64 F)k sh es p rv:mapped s ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->exists val(mid last:state 64 F),mapped mid/\Yx mid=Yx s/\ locals mid=locals s|+ (k,val) /\evaluate(p,mid)=(Some(panSem.Return rv),last) /\Yx t=Yx last.
Proof.
intros M Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail& ->).
assert(L:lookup_code Yi(strlit "extend_memory_cost1")vs=Some(pc,(ls,rt)))by(now rewrite<-(proj1 M)).
set(en:=set_locals ls(dec_clock s))in*.
assert(Check:arithmetic_reader 12(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
pose proof(Yb3 12 _ Check vs pc ls rt L en z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists val,mid,u end.
split;[exact(YI _ en z _ Body M)|];split;[exact Data|auto].
Qed.
Lemma YddW {F}(s t:state 64 F)g e tail rv:code s=Yi ->evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->Yx t=Yx s \/evaluate(tail,s)=(Some(panSem.Return rv),t).
Proof.
intros C Run;destruct(Y95 _ _ _(panLang.Return e)_ _ eq_refl Run)as(w&_&E).
destruct(bool_decide(w=n2w 0));[now right|left].
eapply(YdJ _(Yb3 0) (panLang.Return e)eq_refl s t _);[exact C|exact E].
Qed.
End QakE.
Module QakF.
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
Import QdH Qa1 Qa1S.
Import backend_common.
Import Qpy QvR QaB QaK QaO Qaj Qbf Qam Qc9 Qap QZ.
Local Opaque Yi evaluate.
Import QakE QaG Qbr Qjf QaMt Qab.
Theorem YddX {F}(s t:state 64 F)ev rv:mapped s ->YH ev ->YF s ev ->evaluate(YcOM,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Ev Run;destruct(YddV _ _ _ _ _ _ _ M Run)as(a&m&u&Mm&Dm&Lm&Tail&End).
unfold Yl;rewrite(f_equal fst End:memory t=memory u).
destruct(YddW _ _ _ _ _ _(proj1 Mm)Tail)as[Du|Cont].
{ rewrite(f_equal fst Du:memory u=memory m),(f_equal fst Dm:memory m=memory s);reflexivity. }
destruct(returned_decl _ _ _ _ _ _ _ Cont)as(saved&q&Read&B& ->).
destruct(Yl m ev 32)as[len]eqn:Len.
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
change(eval m(Yhb 32)=Some saved)in Read.
rewrite(Yfl m ev 32 len Em(Ycr m ev 32 Mm Fr ltac:(lia)eq_refl)Len)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaG store _ _ _ _ eq_refl B)as(v&First&After)end.
pose proof(YI _ entry v _ First Mm)as Mv.
destruct(YddV _ _ _ _ _ _ _ Mv After)as(b&m2&u2&Mm2&D2&L2&Rest&End2).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(YaG store _ _ _ _ eq_refl Rest)as(fin&Second&Last)end.
destruct(Ybr _ _ _ _ First)as(Lv&Gv).
assert(Em2:YF m2 ev)by(unfold YF;rewrite(f_equal snd D2:globals m2=globals v),Gv;exact Em).
assert(Saved:Ya m2(strlit "saved")len)by(unfold Ya;rewrite L2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbT m2 fin _(Var Local(strlit "saved"))_ len(YdQ m2 _ ev 32 Em2)Saved Second)as(_&Restored&_).
pose proof(YI _ m2 fin _ Second Mm2)as Mf.
assert(Done:Yx u2=Yx fin)by(eapply(YdJ _(Yb3 0)_ _ fin u2 _(proj1 Mf)Last);reflexivity).
change(memory q(ev+n2w 32)%w=memory s(ev+n2w 32)%w).
rewrite(f_equal fst End2:memory q=memory u2),(f_equal fst Done:memory u2=memory fin),Restored.
unfold Yl in Len;rewrite<-(f_equal fst Dm:memory m=memory s);symmetry;exact Len.
Unshelve. all:reflexivity.
Qed.
End QakF.
Module QakG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qpy QvR Qaj Qap Qadx.
Local Opaque Yi evaluate.
Import QaG QaMt QbI Qab QakF QJ.
Theorem YddY {F}(s t:state 64 F)ev rv:mapped s ->YH ev ->YF s ev ->evaluate(YcOM,s)=(Some(panSem.Return rv),t) ->Yx t=Yx s.
Proof.
intros M Fr Ev E;unfold Yx;f_equal;[|exact(YdEX s t _ _(or_introl eq_refl) (proj1 M)E)].
apply functional_extensionality;intro a;destruct(decide(a=(ev+n2w 32)%w))as[->|Away];[exact(YddX s t ev rv M Fr Ev E)|].
exact(Yh0 YcOM s a(proj1 M) (YdEW s ev a(proj1 M)Ev Away) (YcOM,s) (reached_root _ _)eq_refl _ t E).
Qed.
End QakG.
Module QakH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qa1 QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY.
Import Parameters.
Lemma YddZ {F}(s t:state 64 F)fp sp amount rv:code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->Ya s(strlit "n")amount ->evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->w2n fp+w2n amount<=w2n sp.
Proof.
intros C Fp Sp Order Bytes Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv&u&Read&First&_).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in Read;rewrite Fp in Read;injection Read as<-.
apply Y6Y in First;[|exact C];destruct First as(Test&_).
destruct(YQu _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8W _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg;rewrite Bytes in Narg;injection Narg as<-.
rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Order);lia.
Qed.
End QakH.
Module QakI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qa1 QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY QAd Qar Qad.
Import Parameters.
Import QakH QZT.
Lemma Ydda {F}(s t:state 64 F)fp rv:code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->memory t=memory s/\exists q,globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some p)in P;rewrite Fp in P;injection P as<-.
apply Y6Y in First;[|exact C];destruct First as(Test&Next).
destruct(YQu _ _ _ Test)as(avail&n&_&Narg&_).
cbn[eval set_var set_locals locals]in Narg;rewrite FLOOKUP_UPDATE in Narg.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(q&v&Q&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;cbn in Q;rewrite Narg in Q.
assert(E:q=ValWord(Yac fp n))by(unfold Yac;rewrite align_bitwise_and;injection Q as<-;reflexivity).
subst q;apply Y6Y in Second;[|exact C];destruct Second as(_&Done).
apply(Yavm _ _ _ fp(Yac fp n)_)in Done;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&Mem&G);split;[exact Mem|exists(Yac fp n);exact G].
Qed.
Definition Yddb e:prog 64:=panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[e].
Theorem Yddc {F}(s t:state 64 F)e fp sp amount:code s=Yi ->YZ s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->eval s e=Some(ValWord amount) ->evaluate(Yddb e,s)=(None,t) ->w2n fp+w2n amount<=w2n sp/\YZ t/\locals t=locals s/\memory t=memory s/\ exists q,globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Arenas Fp Sp Order Arg E.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[Yddb evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-].
split;[exact(YddZ entry u fp sp amount _ C Fp Sp Order eq_refl Run)|].
split;[exact(Yazk entry u _ C Arenas Run)|split;[reflexivity|exact(Ydda entry u fp _ C Fp Run)]].
Qed.
End QakI.
Module QakJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY Qad.
Import Parameters.
Import QaeS QakI.
Theorem Yddd {F}(s t:state 64 F)e fp sp amount:code s=Yi ->w2n sp<=scratchEnd ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->eval s e=Some(ValWord amount) ->evaluate(Yddb e,s)=(None,t) ->globals t=globals s|+ (strlit "frame_mem_ptr",ValWord(Yac fp amount)) /\w2n fp+w2n amount<=w2n(Yac fp amount)<=w2n sp.
Proof.
intros C Roof Fp Sp Order Arg E.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[Yddb evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-].
destruct(YdH5 entry u fp sp amount _ C Fp Sp Order Roof eq_refl Run)as(_&_&G&Fit);exact(conj G Fit).
Qed.
End QakJ.
Module QakK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre Qqq QQ QaO QaK Qam Qap Qar.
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
Lemma Ydde {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap nc:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t/\locals t=locals s/\Yl t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(Ya5 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Yddc s u _ fp sp(nc-cap)%w(proj1 M)(proj1 Live)Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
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
apply(YdFn s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+intros k I;rewrite Gt,Gv;apply Keys;exact I.
+split;[intros a H;rewrite Wt by(apply Yrv;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold Yl;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa7.YdI ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QakK.
Module QakL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre Qqq QQ QaO QaK Qam Qap.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT QZ Qbr Qc9 Qjf.
Local Opaque evaluate.
Import QakI QaZ Qre.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Yhb 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(YfP(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(Yddb capacity_delta)(Seq(YHF slack_start capacity_delta)install_capacity).
Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.
Import QakJ QakK Qad.
Definition Yddf {F}(s:state 64 F)ev(base required:word 64):=exists cap fp,Yl s ev 24=Word base/\Yl s ev 40=Word cap/\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ scratchStart<=w2n base/\w2n required<=w2n cap/\w2n base+w2n cap<=w2n fp.
Lemma Yddg {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap nc:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yddf t ev base nc.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
pose proof(Ydde s t ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run Live)as(_&_&Bt&_).
destruct(Ya5 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Yddc s u _ fp sp(nc-cap)%w(proj1 M)(proj1 Live)Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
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
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(Yddd s u _ fp sp(nc-cap)%w(proj1 M)SP Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Gp&FitQ).
exists nc,(Yac fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(YbT _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.
End QakL.
Module QakM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qre QQ QaO QaK Qam Qap Qaj QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import QZ Qaa Qbv QU Qbf QaG QaeJ QakL QbD QdU Qa7.
Lemma Yddh {F}(s t:state 64 F)dst len addr size base newlen rv ev:mapped s ->YH ev ->YF s ev ->eval s dst=Some(ValWord addr) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n addr ->w2n addr+size<=w2n ev ->Ya s(strlit "nlen")newlen ->Yddf s ev base newlen ->evaluate(YdFq dst len,s)=(Some(panSem.Return rv),t) ->Yad t ev.
Proof.
intros M Fr Ev D N Low High New(cap&fp&Base&Cap&Fp&Floor&Fit&EndCap)Run.
destruct(YaG(YHF dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaG(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YRw s u dst len addr size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Clear)as(Loc&Gl&W).
assert(A:eval u(YfP(strlit "ev")32)=Some(ValWord(ev+n2w 32)%w))by(apply YdQ;now rewrite Gl).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
destruct(YbT _ _ _ _ _ _ A V Store)as(_&Length&Other).
assert(Gv:globals v=globals s)by exact(eq_trans(proj2(Ybr _ _ _ _ Store))Gl).
assert(Data:Yx t=Yx v)by(exact(YdJ _(Yb3 0) (panLang.Return(panLang.Const(n2w 0)))eq_refl v t _(proj1(YI _ _ _ _ Store(YI _ _ _ _ Clear M)))End)).
apply(Yem v t ev Data);unfold Yad,load_table;exists fp;rewrite Gv.
assert(Keep:forall i,i=24 \/i=40 ->memory v(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite Other;[apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia|intro E;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;intuition lia]. }
unfold Yl in Base,Cap;rewrite(Keep 24(or_introl eq_refl)),(Keep 40(or_intror eq_refl)),Length,Base,Cap;cbn[theWord];auto.
Qed.
End QakM.
Module QakN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qqq QQ Qap Qaj.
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
Theorem Yddi {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap newlen:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t/\Yl t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\ (forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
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
pose proof(Ype s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yl after ev 24=Word base)by(unfold Yl;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Ydde after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(Pu&Lu&Bu&Room).
split;[unfold P;apply(Ype u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcJ;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
End QakN.
Module QakO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qqq QQ Qap Qaj.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qbg QZ.
Local Opaque evaluate.
Import Q4R QaZ QakK QaC QakN QakL.
Theorem Yddj {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap newlen:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yddf t ev base newlen.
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
pose proof(Ype s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yl after ev 24=Word base)by(unfold Yl;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Yddg after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(c&f&Bc&Cc&PtrFinal&Low&Le&Fits).
exists c,f;repeat split;try assumption;lia.
Qed.
End QakO.
Module QakP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qqq QQ Qap.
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
Import Qbv QZ Q4R QakM QakL QbD.
Theorem Yddk {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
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
assert(Pe:P entry)by exact(Ype s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
assert(R:Yddf entry ev(n2w base) (n2w(len+size))).
{ destruct Buf as(f&Fp&_&_&EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold load_table in EndCap;unfold Yl in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap|- *by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(Yad u3 ev);exact(Yddh entry u3 clear_address expand_quantity(n2w(base+len))size(n2w base)(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New R B3).
Qed.
End QakP.
Module QakQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qqq QQ Qap QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9.
Local Opaque evaluate.
Import Q4R QakN QakM QakO QbD.
Theorem Yddl {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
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
assert(Pe:P entry)by exact(Ype s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(Yddi entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as(Pm&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl mid ev 24 _(proj1(proj1(proj2(proj2 Pm)))) (Ycr mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Yddj entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as Reservation.
change(Yad u3 ev).
exact(Yddh mid u3 clear_address expand_quantity(n2w(base+len))size(n2w base) (n2w(len+size))rv ev Mm Fr(proj1(proj1(proj2(proj2 Pm))))A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Reservation Tail).
Qed.
End QakQ.
Module QakR.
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
Import Qab QMs QjM QaM QKr Qqq QCO Qi9.
Import QSK QbD QakP QakQ.
Lemma Yddm {F} op(u v out:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first val: (op=244 \/op=250) ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached(Yo5 op)u Ydm v ->Ygs v ev rec root bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(Ydm,v)=(Some(panSem.Return val),out) ->Yad v ev ->Yad out ev.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand Buf;pose proof Buf as(fp&Fp&Floor&Len&Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(YdGE op u v Op(proj1 Mu)R)as(amount&Sz&Bound).
destruct(proj1(proj2 Pv))as(f&sp&Fp' &Sp&Ord&Below);rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in*;set(len:=load_table(memory v)ev 32)in*;set(cap:=load_table(memory v)ev 40)in*.
assert(B:Yl v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybx).
assert(L:Yl v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybx).
assert(C:Yl v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybx).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite<-E;exact Sz').
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(Yddk v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia)Expand Pv Buf).
- exact(Yddl v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Pv Buf).
Qed.
End QakR.
Module QakS.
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
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM QKr QCO QLg.
Import Qpy Q1c Qa7 Q8J QakB.
Definition remaining_setup_call f:=YdFG f&&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)remaining_setup_call(Yo5 op)=true/\ fallthrough_check buffer_setup_leaf remaining_setup_call(YddO op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End QakS.
Module QzY.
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
Import Qaa QN QT QJ QaM Qdc.
Import ProtectedGlobal.
Import QG QQ Qak Qaj QaX Qad QaT QhI QbY Qab Qat QfS Qa9 Qap Qa2 Qpy Qa7 Qbv QMs Qcf Qqq QcI Qadx QaMt Qadw QbI QKr QCO Q1c Qf8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QcI Qadx QaMt Qadw QbI Qcf QKr.
Import Qa7 QCO Q1c Qajh Qajt Qbv Qap.
Definition Ylj {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yd5 s bs pl rows n bo arr tx log builder msg fence first/\ordered_message_handles s bs msg.
Lemma YnQ {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ylj s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ylj t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(P&I&H);split;[eapply Ype;eassumption|split;[eapply YiX;eassumption|unfold ordered_message_handles in*;now rewrite(f_equal fst E:memory t=memory s)]].
Qed.
Theorem Yddn {F}(u t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:mapped u ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) -> (f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->Ylj u ev rec root bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Ylj t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live&Ix&Handles)Enter Run;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=YcOM \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:YfJ body en addr).
{ destruct B as[->| ->].
- apply(YdEW en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 Mu)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(Yh0 body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YdEX en t body r B(proj1 Mu)Run)as G.
split;[exact(YdEN u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep G Dom End W Live)|].
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory u a).
{ intros a Hi;apply W;intros i In Eq;rewrite Eq in Hi;destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia. }
assert(Key:Yet u bs tx Yy).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(YdcG u t bs pl rows n bo arr tx log builder msg fence first hp Yy Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory u)msg j).
{ intros j Off;unfold load_table;f_equal;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
End QzY.
Module QeU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qad.
Import Qfh Qaa Qak.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaM Qg0 Qfh QQ QQR QK4 Qon Qbv Qf8 Qajh Qajt.
Definition Yff {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yd5 s bs pl rows n bo arr tx log builder msg fence first/\ordered_message_handles s bs msg.
Lemma Y3L {F}(s t:state 64 F)key f args ev cost bs pl rows n bo arr tx log builder msg fence first:Ytk f=Some cost ->mapped s ->YH ev ->YF s ev ->Yzo s t key f args ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Ev(vs&p&ls&sh&val&z&Args&Look&Run& ->) (Ix&Handles).
set(en:=set_locals ls(dec_clock s))in*.
assert(Transfer:Yff z bs pl rows n bo arr tx log builder msg fence first ->Yff(set_var key val(set_locals(locals s)z))bs pl rows n bo arr tx log builder msg fence first).
{ intros(Iz&Hz);split;[exact(YiX z(set_var key val(set_locals(locals s)z))bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)|exact Hz]. }
apply Transfer.
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_).
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=scratchStart)in Lim.
assert(Frame:globals z=globals s/\forall a,w2n a+8<=w2n hp ->memory z a=memory s a).
{ unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YEV en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp val Ev Read Run)as(Gl&_&Mem).
split;[exact Gl|intros a A;apply Mem;intro Eq;rewrite Eq,Yq in A by lia;lia].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
split;[exact Gl|intros a A;apply Mem;left;lia]. }
destruct Frame as(G&Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(Key:Yet s bs tx Yy).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(YdcG s z bs pl rows n bo arr tx log builder msg fence first hp Yy Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->load_table(memory z)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;f_equal;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
End QeU.
Module QakT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qaz QD1 Qhl Qat QbE Qbh Qa9 QcU QaD Qaj4 Qul QlN QcF Qfu Qgo Qbm QUw Qbi Qec Q8X QaJ.
Lemma Yddo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop(blk:bool)spec item:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->List.In spec(if blk then block_rows++[YaL]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yo item) ->YaT s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yo item) /\YaT t stop item.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaU s base)(if blk then block_rows++[YaL]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybv s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Yba s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,List.In i[104;112;120;168] ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Yq;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell| |]].
+unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in*;destruct blk;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(YrR t hp stop q Grow);apply(Yfc s t hp q R Dom Byte).
assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(YcE s hp _ _ _ _ Contents Base Str b len Seg)as(_&_&Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem Yddp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygz s tx(YE bs) ->Yb0 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->Ygz t tx(YE bs) /\Yb0 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Yddo s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Yddo s t bs pl rows n bo arr tx log builder msg fence first hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Yddo s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End QakT.
Module QakU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 QaD Qaj4 Qul Qgo QUw Qbi Q8X QaJ QeU Qajt Qbv QakT QacW.
Lemma Yddq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->Ydg t bs pl rows n bo arr tx log builder msg fence first/\Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((R&C&Ix) &Handles)G H Pt Al Span Bg Tg D B K.
pose proof(Yd7Z s t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)hp stop(or_intror(conj eq_refl eq_refl))G H Pt Al Span Bg Tg D B K)as Gt.
pose proof(Yddp s t bs pl rows n bo arr tx log builder msg fence first hp stop R H Pt(proj1 Span)C Ix D B K)as CI.
split;[exact Gt|split;[exact(conj(YcyG t bs pl rows n bo arr tx log builder msg fence first Gt)CI)|]].
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&Top&End&_);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Fit:forall j,j<=168 ->w2n(msg+n2w j)%w=w2n msg+j)by(intros j Off;apply Yq;pose proof(w2n_lt hp);lia).
assert(Slots:forall j,j=152 \/j=160 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j J;unfold load_table;rewrite K;[reflexivity|rewrite Fit by lia;lia|].
intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Fit in Eq by lia;lia. }
unfold ordered_message_handles in*;rewrite(Slots 152(or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Handles.
Qed.
End QakU.
Module QakV.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import QbK Qaq QiB Qac Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5 QacF.
Import asm.
Import panLang.
Import Q2D Qae Qa4 Qac Qap QacY QaEt QaAM Qmx Qai QQ Qa5r QaU.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ygq s ->lower<=clock(snd(evaluate(Ygq,s))) ->w2n addr<scratchStart ->forall initial site args,YJ site(strlit "compute_jumpdests")args ->YcR Ygq s(YnW addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaP _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd7c start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbVY u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y44(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold YnW in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Ygq)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QaD QakU QeU.
Theorem Yddr {F}(start en s t:state 64 F)lower child bs pl rows n bo arr tx log builder msg fence first rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en Ygq s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ydg t bs pl rows n bo arr tx log builder msg fence first/\Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P Root Ev Cells Fr Link At Ix G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 6)Ygq Checks s t _(YN _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yddq s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yez Ygq s(YnW a(memory s a))Ygq).
{ refine(YAr _ _ _(YyH a(memory s a))Y5b _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure u z o(YN _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QakV.
Module QakW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QbK QiB Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5 QacF.
Import asm.
Import panLang.
Import Q2D QacP Qae Qa4 Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yez YaN en(YnW addr initial)YpI.
Proof.
intros M Ev Cells V Away Below.
refine(YAr _ _ _(YyH addr initial)Y5b _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s z o(YN _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)YpI)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QaD QakU QeU.
Theorem Ydds {F}(en s t:state 64 F)child bs pl rows n bo arr tx log builder msg fence first:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en YpI s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YpI,s)=(None,t) ->Ydg t bs pl rows n bo arr tx log builder msg fence first/\Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Cells Fr Link At Ix G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 0)YpI Checks s t _(YN _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yddq s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End QakW.
Module QakX.
Import QaD Qai.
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
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qat Qcd QfS Qa9 QcH Qau.
Import alignment.
Import alignment.
Import QDS Qba QO5 Qcd QCh Qbj Qdw Q2i Qacd Qaco Qig Q77 Qln Qap QjU Qb2 Qaj6 Qaj7 QBp Q6X QadP Qaj8 Qx5.
Theorem Yddt input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->YfF ex floor child account storage ->Ybi ex child msg ->YH child ->w2n bs<=w2n(Yo account) ->w2n bs<=w2n(Yo storage) ->(forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists top,YfF ef top child account storage/\Ybi ef child msg.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query R Links Fr LA LB Ord Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd8E input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys Active LocalSite U P Time G Order Floor Key Fit Query Run)as(Gef&We).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(Lef:Ybi ef child msg)by(exact(YdaO ex ef dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord We Links)).
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yi5 ex mark _ _ _ _ Entry R)as Rm;pose proof(YoC ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(YdaQ mark after bs pl rows n bo arr tx log builder msg fence first owns child floor account storage row target "addr" Cover Mm Gm Fr Rm Lm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&La&ha&Ra).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Rpair:YaV result bs tx msg fence first owns/\Ybi result child msg/\exists h,YfF result h child account storage).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga|].
exact(conj(YoC after result _ _(f_equal(@memory _ _)Hit)La)(ex_intro _ ha(Yi5 after result _ _ _ _ Hit Ra))).
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(YdaQ m z bs pl rows n bo arr tx log builder msg fence first owns child ha account storage row target "addr" Cover M2 G2 Fr(Yi5 after m _ _ _ _ Fm Ra)(YoC after m _ _(f_equal(@memory _ _)Fm)La)(or_introl eq_refl)A Fit Query W)as(G3&Lz&hz&Rz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(reached_trans _ _ _ _ _ _ LocalSite Where)as At.
destruct(YdaP input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v child hz account storage D Sys Active At U P G3 Floor K3 Fit Query Rz Lz Fr LA LB Ord Read Time)as(hl&Rl&Ll).
pose proof(proj1(Yd7s input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active At U P G3 Floor K3 Fit Query Read Time))as End.
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
exact(conj(YoC last result _ _(f_equal(@memory _ _)Final)Ll)(ex_intro _ hl(Yi5 last result _ _ _ _ Final Rl))). }
destruct Rpair as(Gr&Lr&hr&Rr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YdBn result bs pl rows n bo arr tx log builder msg fence first owns Gr Cover)as Rt.
destruct(YGI result bs pl rows n bo arr tx log builder msg fence first child hr account storage Rt Rr(proj1 Lr)(proj2 Lr))as(h' &H' &_&_&R').
assert(Eq:hp=h')by(change(Yn result hp)in H;unfold Yn in H,H';rewrite H in H';now injection H');subst h'.
assert(High:forall addr,scratchStart<=w2n addr ->memory lookup addr=memory result addr)by(intros addr Above;exact(Yd8C input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup addr D(reached_trans _ _ _ _ _ _ Sys Site)Matched Above)).
pose proof(Yda7 result lookup hp child account storage R' Fr Dom Byte Old High)as Rk.
assert(Lk:Ybi lookup child msg).
{ refine(YdaO result lookup dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord _ Lr).
intros addr[(Low&End)|(Above&_)];[apply Old;lia|exact(High addr Above)]. }
destruct(YdaR lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv hp child account storage(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Fr Rk Lk Code)as(top&Rc).
exists top;exact(conj(Yi5 codefin ef _ _ _ _ Exit Rc)Lef).
Qed.
End QakX.
Module QZK.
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
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qax Qer.
Import alignment.
Import Qbv Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab Qaj QMs QaM QKr Qhl QaT Qat Qad Qa9 Qby Qbg QaB Qr7 Qbe Qap QaeF Qajt QaS Qbv.
Lemma Yddu {F}(s t:state 64 F)bs msg:Yx t=Yx s ->ordered_message_handles s bs msg ->ordered_message_handles t bs msg.
Proof. intros D;unfold ordered_message_handles;now rewrite(f_equal fst D:memory t=memory s). Qed.
Lemma Yddv {F}(s t:state 64 F)name src rest bs msg ret:mapped s ->YaJ(w2n msg+176)(globals s) ->ordered_message_handles s bs msg ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists u last,mapped u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M(hp&Ptr&ML&Ceiling)Buf Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaG(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YI _ _ _ _ Copy Mb)|split;[|split;[exact Tail|now rewrite Exit]]].
assert(Keep:forall i,i+8<=176 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;rewrite(Kept _);[exact(f_equal(fun m=>m _)Mem)|left].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Buf.
Qed.
End QZK.
Module QyM.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 Qaj QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QbO Qhl Qat QbE Qa9 QcU QaD Qaj4 Qul QcF Qgo Qbm QUw Qbi Qf8 QeU QZK QRI QajJ.
Lemma Yddw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yd5 s bs pl rows n bo arr tx log builder msg fence first ->w2n key+20<=w2n bs ->Yet s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbE;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaU s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yo q) ->YaT s hp q ->Yaw q=20 ->Ydal hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybv s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Yba s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaL])old YaL b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yff s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I&O)E D B;exact(conj(YiX s t bs pl rows n bo arr tx log builder msg fence first I E D B)(Yddu s t bs msg E O)).
Qed.
End QyM.
Module QakY.
Import QaD Qai Qaa.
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
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qba Qdw Qb3 Q0d QacP QF0 Qhl Qaca Q77 Qig Qx5 Qb2 Qln Qat QakX QjU Qap Qbv QyM QDV Qf8 QeU Qajt.
Theorem Yddx input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yff warmed bs pl rows n bo arr tx log builder msg fence first ->Yet warmed bs tx key ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YfF warmed floor child account storage ->Ybi warmed child msg ->YH child ->w2n bs<=w2n(Yo account) ->w2n bs<=w2n(Yo storage) ->(forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\Yff post bs pl rows n bo arr tx log builder msg fence first/\exists top,YfF post top child account storage/\Ybi post child msg.
Proof.
intros D start Sys Active At U P Time base owns G(Ix&Oh)Mode Order Floor K Al Gap Rows Links Fr Fa Fb Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd8E input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?ex)=_=>destruct(Yddt input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)child floor account storage D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap) (Yi5 warmed ex _ _ _ _ eq_refl Rows)Links Fr Fa Fb Ord Call)as(top&R&L)end.
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YdcF input ctxt s0 k sys ex ef lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry))U P Time Floor(YiX warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)Order eq_refl(YC6 warmed ex bs tx key Mode eq_refl eq_refl eq_refl)Call)as Ifin end.
assert(Ordfin:ordered_message_handles ef bs msg).
{ pose proof G as(h&_&_&_&_&_&_&_&_&_&Top&Lim&_).
assert(Slots:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory warmed)msg i).
{ intros i Off;unfold load_table;rewrite Keep;[reflexivity|left;unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Oh. }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|split;[eapply(lookup_handles_data ef);[exact(conj Ifin Ordfin)|reflexivity|reflexivity|reflexivity]|];exists top;split;[eapply(Yi5 ef);[reflexivity|exact R]|exact L]]]]].
Qed.
End QakY.
Module QakZ.
Import QaD Qaa.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qhl Qaa Qap Qbv QeU Qajt Qak3 QajW QacK QaJ Qf8 Q8X.
Lemma Yddy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydg t bs pl rows n bo arr tx log builder msg fence first ->Yd7B s t hp stop ->aligned 3 hp ->w2n hp+24<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yff t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs tx hp.
Proof.
intros((G&C&A&B) &O)Gt(Ptr&Gl&Obs)Al Span Dom Byte.
assert(Pt:Yn t stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof G as(h&_&_&_&P&_&_&Bs&Tx&Fence&Msg&Hi&_);unfold Yn in P;rewrite Ptr in P;injection P as<-.
assert(Keep:forall x,w2n x+8<=w2n hp ->memory t x=memory s x)by(intros x H;apply Obs;now left).
split;[split;[split;[exact(YcyG t bs pl rows n bo arr tx log builder msg fence first Gt)|split]|]|].
- exact(YdaN s t hp stop tx _ C Ptr Pt ltac:(lia)ltac:(lia)Dom Byte Keep).
- exact(Ydc2 s t bs pl rows n bo arr tx log builder msg fence first hp stop G(conj A B)Ptr Pt ltac:(lia)Dom Byte(fun x _=>Keep x)).
- assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j L;unfold load_table;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact O.
- right;exact(YddD s t bs pl rows n bo arr tx log builder msg fence first hp stop G A B Ptr Pt Al ltac:(lia)Dom Byte Keep).
Qed.
End QakZ.
Module Qaka.
Import Qaa.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Q0d Qhl Qaa Qap Qbv QeU Qajt Qf8 Qaix Qajh.
Lemma Yddz {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Yet s bs tx key ->evaluate(Yd73 fee,s)=(None,t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs tx key.
Proof.
intros M Fr Ev(Ix&Order)Key Run;destruct(returning_delegation_fee s t child fee M Ev Run)as(_&G&Words).
pose proof Ix as((hp&_&_&_&H&_&Lim&Bs&Tx&Fence&Msg&First&_) &_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fit;apply Words;intro Eq;rewrite Eq in Fit;rewrite Yq in Fit by(destruct Fr as(_&End&_);change(w2n child+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;pose proof(proj1 Fr);lia. }
destruct(YdcG s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H G Dom Byte Keep)as(It&Kt).
split;[split;[exact It|]|exact Kt].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j L;unfold load_table;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End Qaka.
Module Q0Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat Qa9 QaD Qaj4 Qul Qs2 QsA Qbi QRI QUw Qgo Qajt Qbv.
Theorem Yde0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->ordered_message_handles t bs msg.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yl s msg 152=Word(Yo r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfV _ _)Away base len Own));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Off;unfold load_table;f_equal;apply(W fence(w2n first-w2n fence));pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(L&Len&End);try assumption.
- exact(proj1(YfV _ _)Away fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Idx.
Qed.
End Q0Q.
Module Qakb.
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
Import QU QQ QZ Qjf Qc9 Qap Qa2 Qpy Qa7 QJ QaM Qaj.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa9.
Import Qab Qaj QMs QaM QKr Qhl QaT Qat Qbj QaB QaL QCk QRs QRI QgY Qaz QR6 QRH Qul Qec Qak8 QaJ Qf8 QeU Q0Q QZK.
Theorem Yde1 {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Yet s bs tx addr ->Ya s(strlit "addr")addr ->Yak t bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs tx addr.
Proof.
intros M Ev(D&Slot)Field0((Rs&Cache&Idx) &Order)Mode Addr Rt Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tables:Yak en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycu s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yl en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
pose proof(YdaI en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yx2 s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(YddJ en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(Yek s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(Yde0 en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
split;[split;[exact(conj Rt(conj(Yx2 fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(Yek fin t _ _ FrT Ifin)))|exact(Yddu fin t bs msg(f_equal(@Yx _)FrT)Ofin)]|].
destruct Mode as[High|(Acc&Block)];[now left|right].
destruct(YddI en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YJS true s en _ _ eq_refl Acc) (YDU s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af&Bf).
exact(conj(YJS true fin t _ _ FrT Af)(YDU fin t _ _ FrT Bf)).
Qed.
End Qakb.
Module Qakc.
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
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM Qaj.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa9.
Import Qab Qaj QMs QaM QKr Qhl QaT Qat Qbj QaL QgY QR6 QaJ Qf8 QyM QeU Q0Q Q0d Qakb QDV.
Lemma Yde2 {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Yet s bs tx key ->Yak t bs pl rows n bo arr tx log builder msg fence first ->evaluate(delegated_warm,s)=(None,t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs tx key.
Proof.
intros M K Ev Slot Fld Ix Mode Rt Run.
destruct(Ydh s t None _ _ Run)as(fn&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Rz:Yak z bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycu t z bs pl rows n bo arr tx log builder msg fence first(eq_sym Outer)Rt)).
destruct(Yde1 entry z child tab key ret bs pl rows n bo arr tx log builder msg fence first M Ev Slot Fld(lookup_handles_data s entry bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)(YC6 s entry bs tx key Mode eq_refl eq_refl eq_refl)eq_refl Rz Call)as(Iz&Kz).
split;[exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yx _)Outer)(f_equal(@memaddrs _ _)Outer)(f_equal(@be _ _)Outer))|exact(YC6 z t bs tx key Kz(f_equal(@Yx _)Outer)(f_equal(@memaddrs _ _)Outer)(f_equal(@be _ _)Outer))].
Qed.
End Qakc.
Module Qakd.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qgk Qab.
Import QaT QaL Qae.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU QF0 Qbj QaZ Qad Qae Qr7 Qbe QacG QaL.
Import QaT Qacv QR2 Qdw Qhl QaD Qa9 QcH Qau QDS QacQ QacG Q0d Qaix QjU Qx5 QcU Qap Q6W Qaka Qakc QDV QyM QeU QaJ Qf8.
Theorem Yde3 {F}(copied last:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first owns floor hp account storage:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns -> (forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->Yff copied bs pl rows n bo arr tx log builder msg fence first ->Yet copied bs tx key ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->YfF copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yn copied hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\(Yff warmed bs pl rows n bo arr tx log builder msg fence first/\Yet warmed bs tx key) /\YaV warmed bs tx msg fence first owns/\(exists stop target,w2n floor<=w2n stop/\YfF warmed stop child target storage) /\forall a,YJQ owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Cover I0 Mode Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root YlD copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
pose proof(lookup_handles_data copied mid bs pl rows n bo arr tx log builder msg fence first I0 Data Dom Byte)as Im.
pose proof(YC6 copied mid bs tx key Mode Data Dom Byte)as Km0.
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YFM,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yn mid hp)by(unfold Yn;rewrite Gl;exact H).
assert(Rm:YfF mid floor child account storage).
{ destruct Rows as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
unfold YfF;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yh6 copied mid floor account Mem Dom Byte Ra)(conj(Yh6 copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YJ2 copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya5 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd7M mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact(Yddz mid warmed child 100 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Branch)|split;[exact Gw|]]].
destruct(Yda6 mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw&_).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya5 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd7M mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8W paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[|split;[exact Gw|]]].
{ destruct(Yddz mid paid child 3000 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Fee)as(Ip&Mp).
exact(Yde2 paid warmed child tab key bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Ip Mp(YcyG warmed bs pl rows n bo arr tx log builder msg fence first(YC8 warmed bs tx msg fence first owns _ Cover Gw))Warm). }
destruct(Yda6 mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp&_).
assert(Hp:Yn paid hp)by(unfold Yn;rewrite GpGl;exact Hm).
destruct(YdBj paid warmed child tab key floor hp account storage(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_&stop&target&Span&Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qakd.
Module Qake.
Import QaD QaU Qai.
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
Import Qaj QQ QY QgW QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qac Qaj QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qdw Qb3 Qhl Qig Qbr QacU Q6W Qaca Qch Qap Ql4 Q2D QMR Qaiz QBp QjU Qb2 Qbv Qbk Qco QacV QJy QaJ Qx5 Qaj0 Qaj1 Qaj3 Qln QakV QakW QakY QakZ Qakd QyM QeU.
Theorem Yde4 input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->Yl en child 112=Word msg ->FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child) ->YH child ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yff gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YfF gate floor child a b ->Ybi gate child msg ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->(forall f,f=168 \/f=176 ->YgY en(child+n2w f)%w) ->evaluate(Yf1,gate)=(YdZ raised rv,ended) ->Yff ended bs pl rows n bo arr tx log builder msg fence first/\exists hp acc,YfF ended hp child acc b/\Ybi ended child msg.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Ev Fr G Ig Order Floor Rows Links Fa Fb Ord Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry Guard))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u h acc,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->Ydg u bs pl rows n bo arr tx log builder msg fence first ->YfF u h child acc b ->Ybi u child msg ->exists hp,YfF ended hp child acc b/\Ybi ended child msg).
{ intros u h acc At End Gu Ru Lu;exact(YdaA start en u ended lower child bs tx msg fence first base rv pl rows n bo arr log builder h acc b Ms(Yaa _ _ _ D)U P Root Ev0 Cells Fr Link At Reg Gu End Tm(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ Gu)Ru Lu Ord). }
assert(FinishIx:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->Ydg u bs pl rows n bo arr tx log builder msg fence first ->Yff u bs pl rows n bo arr tx log builder msg fence first ->Yff ended bs pl rows n bo arr tx log builder msg fence first).
{ intros u At End Gu Iu;exact(proj2(Yddr start en u ended lower child bs pl rows n bo arr tx log builder msg fence first rv Ms(Yaa _ _ _ D)U P Root Ev0 Cells Fr Link At Iu Gu End Tm)). }
destruct(YJM gate ended raised rv bs tx msg fence first base M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(-> &Next&End);destruct(Finish gate floor a(reached_trans _ _ _ _ _ _ Guard Next)End G Rows Links)as(h&R&L);split;[exact(FinishIx gate(reached_trans _ _ _ _ _ _ Guard Next)End G Ig)|];exists h,a;auto. }
pose proof(path_mapped _ _ _ _ M At)as Mc.
destruct(YGI gate bs pl rows n bo arr tx log builder msg fence first child floor a b(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ G)Rows(proj1 Links)(proj2 Links))as(h&H&_&Lim&Rh).
pose proof Obs as(Ptr&GcGl&_);assert(E:h=key)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
pose proof G as(h&_&_&_&Ph&_&_&_&_&_&MsgEnd&Bound&_).
assert(E:h=key)by(change(Yn gate h)in Ph;unfold Yn in Ph,Ptr;rewrite Ph in Ptr;now injection Ptr);subst h.
pose proof Gc as(h&_&_&_&Hp&Ah&Hi&_).
assert(Hc:Yn copied stop)by(unfold Yn;rewrite GcGl,FLOOKUP_UPDATE;reflexivity).
assert(E:h=stop)by(change(Yn copied h)in Hp;unfold Yn in Hp,Hc;rewrite Hp in Hc;now injection Hc);subst h.
assert(Rc:YfF copied key child a b)by(exact(Yda8 gate copied key key stop child a b Rh(N.le_refl _)Fr ltac:(lia)Obs ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbk.reached_byte_order _ _ _ _ At))).
pose proof(Yda9 gate copied msg child key stop Links Fr ltac:(lia)ltac:(lia)Obs)as Lc.
destruct(Yddy gate copied bs pl rows n bo arr tx log builder msg fence first key stop Ig(YC8 copied bs tx msg fence first(Yai base key stop)base(fun b n O=>or_introl O)Gc)Obs Al Gap ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbk.reached_byte_order _ _ _ _ At))as(Ic&Mode).
destruct raised.
- change(end_arm=ended)in Same;subst end_arm.
pose proof(Yd7W copied last rv(proj1 Mc)Tail)as Data.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(f_equal fst Data:memory last=memory copied)as Mem.
pose proof(lookup_handles_data copied last bs pl rows n bo arr tx log builder msg fence first Ic Data Dom Byte)as Il.
split;[eapply(lookup_handles_data last);[exact Il|exact(f_equal(@Yx _)Exit)|exact(f_equal(@memaddrs _ _)Exit)|exact(f_equal(@be _ _)Exit)]|].
exists key,a;exact(conj(Yi5 last ended _ _ _ _ Exit(child_rows_data copied last _ _ _ _ Mem Dom Byte Rc))(YoC last ended _ _(f_equal(@memory _ _)Exit)(YoC copied last _ _ Mem Lc))).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Same;destruct Same as(Next&EndArm).
assert(Ec:FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child))by(rewrite GcGl,FLOOKUP_UPDATE;exact Ev).
set(tab:=load_table(memory copied)child 168).
assert(Slot:Yan copied child 168 tab)by(split;[apply(Ycr copied child 168 Mc Fr);[lia|reflexivity]|apply Ybx]).
pose proof(proj1 Lc)as Field;change(tab=load_table(memory copied)msg 152)in Field.
assert(Msg:Yl copied msg 152=Word tab)by(rewrite Field;apply Ybx).
set(owns:=Yai base key stop).
destruct(Yde3 copied last child tab key bs pl rows n bo arr tx log builder msg fence first owns key stop a b Mc Fr Key Ec Slot Msg Gc(fun b n O=>or_introl O)Ic Mode ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rc(N.le_refl _)Al Hc Ah Hi ltac:(lia)Tail)as(warmed&fin&W&End&Back&Kw& (Iw&Mw) &Gw& (top&acc&Span&New) &Keep).
destruct(YdaD copied warmed bs tx msg fence first owns child Gc(or_introl Reg)Fr Keep Lc)as(Lw&Pc).
assert(Ea:Yo acc=Yo a)by(rewrite(proj1 New),Pc;exact(eq_sym(proj1 Rc))).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(Yddx input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child top acc b D Sys Entry(reached_trans _ _ _ _ _ _ Guard Path)U P Time Gw Iw Mw Order Floor Kw Al Gap New Lw Fr ltac:(now rewrite Ea)Fb Ord End)as(post&z&Stores&Done&Eq&Gz&Ip&t&Rz&Lz).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
assert(BasePost:Ydg post bs pl rows n bo arr tx log builder msg fence first)by(exact(YC8 post bs tx msg fence first owns base(fun b l O=>or_introl O)Gz)).
destruct(YdaB en post z child bs tx msg fence first base pl rows n bo arr log builder t acc b Me Ev0 Cells Fr Link Pub Reg BasePost Done(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ BasePost)Rz Lz)as(h&Res&Lres).
destruct(Ydds en post z child bs pl rows n bo arr tx log builder msg fence first Me Ev0 Cells Fr Link Pub Ip BasePost Done)as(BaseZ&Iz).
assert(Fz:Yj end_arm=Yj z)by(now rewrite Exit,Back,Eq).
assert(BaseArm:Ydg end_arm bs pl rows n bo arr tx log builder msg fence first)by(change(YaV(Yj end_arm)bs tx msg fence first base);now rewrite Fz).
destruct(Finish end_arm h acc(reached_trans _ _ _ _ _ _ Guard Next)EndArm BaseArm(Yi5 z end_arm _ _ _ _ Fz Res)(YoC z end_arm _ _(f_equal(@memory _ _)Fz)Lres))as(final&Rfin&Lfin).
split;[eapply(FinishIx end_arm);[exact(reached_trans _ _ _ _ _ _ Guard Next)|exact EndArm|exact BaseArm|eapply(lookup_handles_data z);[exact Iz|exact(f_equal(@Yx _)Fz)|exact(f_equal(@memaddrs _ _)Fz)|exact(f_equal(@be _ _)Fz)]]|].
exists final,acc;auto.
Qed.
End Qake.
Module Qakf.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qac Qaj QhI Qan QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q7f QOm QDF QMR Q9p QoG Qln QakX QjU Qb2 Qx5 Qbv QyM QeU Qf8 Qajt.
Theorem Yde5 input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Yff en bs pl rows n bo arr tx log builder msg fence first ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->(forall f,f=168 \/f=176 ->YgY en(child+n2w f)%w) ->forall floor a b,YfF en floor child a b ->Ybi en child msg ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->evaluate(YaN,en)=(YdZ raised rv,ended) ->exists gate z hp,reached YaN en Yf1 gate/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj ended=Yj z/\Ydg gate bs pl rows n bo arr tx log builder msg fence first/\Yff gate bs pl rows n bo arr tx log builder msg fence first/\YfF gate hp child a b/\Ybi gate child msg.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Handles G Order Floor Ord low a b Rows Links LA LB Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ raised rv,last))in Eval.
destruct(YGW raised YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros cell Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Fex:Yj ex=Yj en)by(now rewrite Frame,Eq).
destruct(lookup_handles_data en ex bs pl rows n bo arr tx log builder msg fence first Handles(f_equal(@Yx _)Fex)(f_equal(@memaddrs _ _)Fex)(f_equal(@be _ _)Fex))as(Ix&Ox).
pose proof(YdcF input ctxt s0 k sys ex ef lower ptr val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry AtEx)U P Time Floor Ix Order Arg(Yddw ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Iy.
assert(Oy:ordered_message_handles ef bs msg).
{ assert(Keep:forall j,j+8<=176 ->load_table(memory ef)msg j=load_table(memory ex)msg j).
{ intros j Off;unfold load_table;rewrite Word;[reflexivity|left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Ox. }
assert(R0:YfF ex low child a b)by(apply(Yi5 en ex);[now rewrite Frame,Eq|exact Rows]).
assert(L0:Ybi ex child msg)by(apply(YoC en ex);[change(memory(Yj ex)=memory en);rewrite Frame,Eq;reflexivity|exact Links]).
destruct(Yddt input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)child low a b D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q R0 L0 Fr LA LB Ord Call)as(hp0&Re&Le).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ destruct raised;[exact(Yd6w _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
exists gate,z,hp0;split;[exact Site|split;[exact R|split;[now rewrite Final,Exit,Z|split;[exact Gg|]]]].
assert(Eg:Yj gate=Yj ef)by(now rewrite Gp,FramePost).
split;[exact(lookup_handles_data ef gate bs pl rows n bo arr tx log builder msg fence first(conj Iy Oy)(f_equal(@Yx _)Eg)(f_equal(@memaddrs _ _)Eg)(f_equal(@be _ _)Eg))|].
exact(conj(Yi5 ef gate _ _ _ _ Eg Re)(YoC ef gate _ _(f_equal(@memory _ _)Eg)Le)).
Qed.
End Qakf.
Module Qakg.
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
Import QG QT QN QJ Qaf Qac QQ Qai Qar QzZ QfF QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qab QiB QS8 QY Qlr QaF2 QZC QaEz Qln Qig Qgk Qaj Qdg.
Theorem Yde6 {F}(start x en entry:state 64 F)lower child rec a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x Ya4 en ->Yx en=Yx x ->reached Ya4 en YaN entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->YgY entry a.
Proof.
intros M B U P Rx T Layout Re Eq Visit Cur Above;pose proof(proj1 M)as C.
destruct(Yd7y start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YY6 op z ret Run)as Tick.
pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YIz op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:YZ en).
{ exists hp,fp,sp;split;[unfold YaH;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(YN _ _ C _ _ Depth)as Ce.
destruct(YHk start en C Depth)as(_&other&R&Init);rewrite G,Cur in R;injection R as<-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbrG start en u q M B Depth A Path Observer)].
destruct(YbrA en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qakg.
Module Qakh.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QbK QiB Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaG Qln QaN5.
Import asm.
Import panLang.
Import Q2D QacP Qap QQ Qln.
Import Qig Qacu.
Lemma Yde7 {F}(en:state 64 F)child msg a:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->forall initial p,Y5b p=true ->forall s r t,reached YaN en p s ->YnW a initial s ->evaluate(p,s)=(r,t) ->YnW a initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s t r(YN _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;assert(Msg:forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w).
{ intros i In Bad;assert(i<=168)by(repeat destruct In as[<-|In];try contradiction;lia);apply(f_equal w2n)in Bad;rewrite Yq in Bad by(change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Frame:forall i,List.In i[48;56;80] ->a<>(child+n2w i)%w).
{ intros i In Bad;assert(i<=80)by(repeat destruct In as[<-|In];try contradiction;lia);apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold YnW in*;rewrite(Yd8R en s t child msg a _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma Yde8 {F}(en s t:state 64 F)child msg rv a:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->YgY en a ->reached YaN en Ygq s ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:Yez YaN en(YnW a(memory s a))Ygq).
{ refine(YAr _ _ _(YyH _ _)Y5b _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(Yde7 en child msg a M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbrI en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma Yde9 {F}(en s t:state 64 F)child msg a:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->reached YaN en YpI s ->evaluate(YpI,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:Yez YaN en(YnW a(memory s a))YpI).
{ refine(YAr _ _ _(YyH _ _)Y5b _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(Yde7 en child msg a M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qakh.
Module Qaki.
Import QR2 QaD QaU Qai Qaa.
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
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qba Qb3 Qhl Qig Qaa Qbr Qm6 QacU QacX Qaca Qch Qap Q2D QMR Qacr Qln QR2 Qacw Qacx QW5 Q2i Qbe Qakh.
Theorem YdeA input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->scratchStart<=w2n y<w2n child ->YgY en y ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\memory ended y=memory gate y).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yde8 en u ended child msg rv y Me Ev Cells Fr Link Size J Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Z input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yde9 en post z child msg y Me Ev Cells Fr Link Size J AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qaki.
Module Qakj.
Import QaD Qai Qaa.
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
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q2i Q7f QOm QDF QMR Qcu QFM QoG Qln Qaki.
Theorem YdeB input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->scratchStart<=w2n y<w2n child ->YgY en y ->evaluate(YaN,en)=(YdZ false rv,ended) ->memory ended y=memory en y.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YdeA input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first y D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(memory(Yj ended)y=memory en y);rewrite Final,Exit,Z;change(memory z y=memory en y).
rewrite Held;apply Obs;right;exact(conj(proj1 J)OrdLink).
Qed.
End Qakj.
Module Qakk.
Import QR2 QaD QaU Qai Qaa.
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
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qba Qb3 Qhl Qig Qaa Qbr Qm6 QacU QacX Qaca Qch Qap Q2D QMR Qacr Qln QR2 Qacu Qacw Qacx QW5 Q2i Qbe.
Theorem YdeC input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 112)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 32=Yl gate msg 32/\Yl ended child 112=Yl gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 32)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+32)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd8U en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Z input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd8V en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qakk.
Module Qakl.
Import QaD Qai Qaa.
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
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q2i Q7f QOm QDF QMR Qcu QFM QoG Qln Qakk.
Theorem YdeD input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->YgY en(child+n2w 112)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended msg 32=Yl en msg 32.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YdeC input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Recipient&_).
change(Yl(Yj ended)msg 32=Yl en msg 32);rewrite Final,Exit,Z;change(Yl z msg 32=Yl en msg 32);rewrite Recipient;unfold Yl;apply Obs;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qakl.
Module Qakm.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qaa Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qac.
Import Qbr QaG FrameIterationWork Qgk Qab.
Import QaT QaL Qae Qaa.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qc9.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU QF0 Qbj QaZ Qae Qr7 Qbe QacG QaL Qam.
Import QaT Qacv QR2 Qdw Qhl Qa9 QcH Qau QDS Qap QacQ QacG Q0d QfQ Qbr Qc9 Qa2.
Lemma YdeE {F}(s t:state 64 F)child fee:mapped s ->YH child ->YF s child ->fee<dimword 64 ->evaluate(Yd73 fee,s)=(None,t) ->Ybw t child 64+fee=Ybw s child 64.
Proof.
intros M Fr Ev Fit Run.
destruct(Ydh s t None _ _ Run)as(b&ls&sh&v&u& (vs&Args&Lookup&_) &Call&Frame&_).
change(Some[ValWord(n2w fee)]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M),Y73 in Lookup;injection Lookup as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "amount")(n2w fee))by(unfold entry,Ya;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl s child 64)as[before]eqn:Gas.
pose proof(YWQ entry u child before(n2w fee)v Ev A(Yfl entry child 64 before Ev(Ycr s child 64 M Fr ltac:(lia)eq_refl)Gas)Call)as(after&Paid&Eq).
assert(Mem:memory t=memory u)by exact(f_equal(@memory _ _)Frame).
unfold Ybw;rewrite Gas;unfold Yl;rewrite Mem,Paid;rewrite w2n_n2w,N.mod_small in Eq by exact Fit;exact Eq.
Qed.
Theorem YdeF {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\exists fee,(fee=100 \/fee=3000) /\Ybw warmed child 64+fee=Ybw copied child 64/\Yl warmed child 192=Yl copied child 192.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root YlD copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YFM,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YJ2 copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya5 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
assert(C64:Ybw mid child 64=Ybw copied child 64)by(unfold Ybw,Yl;rewrite Mem;reflexivity).
assert(Sep:forall j,List.In j[64;192] ->YJQ owns(child+n2w j)%w).
{ intros j J;right;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top;change(2952790016<=w2n child)in Low;change(2952790016<=w2n(child+n2w j)%w);destruct J as[<-|[<-|[]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Apart:forall i,List.In i[64;184] ->(child+n2w 192)%w<>(child+n2w i)%w).
{ intros i[<-|[<-|[]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
destruct(negb _)in Branch.
- destruct(Yd7M mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
exists 100;split;[now left|split].
+rewrite<-C64;exact(YdeE mid warmed child 100 Mm Fr Em ltac:(change(100<18446744073709551616);lia)Branch).
+destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid).
unfold Yl;rewrite(Paid _(Apart 64 ltac:(cbn;auto)) (Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
- destruct(Ya5 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd7M mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8W paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
exists 3000;split;[now right|split].
+rewrite<-C64;unfold Ybw,Yl at 1;rewrite(Keep _(Sep 64 ltac:(cbn;auto)));exact(YdeE mid paid child 3000 Mm Fr Em ltac:(change(3000<18446744073709551616);lia)Fee).
+destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid).
unfold Yl;rewrite(Keep _(Sep 192 ltac:(cbn;auto))),(Paid _(Apart 64 ltac:(cbn;auto))(Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
Qed.
End Qakm.
Module Qakn.
Import QaD QaU Qai Qaa.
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
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qb3 Qhl Qig Qaa Qbr Qm6 QacU Qaca Qch Qap Q2D QMR Qln Qacx Qbe Qaiq Qakm Qa2.
Theorem YdeG input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs -> (forall j,List.In j[64;192] ->YgY en(child+n2w j)%w) ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) ->exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybw ended child 64+fee=Ybw gate child 64/\Yl ended child 192=Yl gate child 192.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Orders Handle Run.
assert(Safe:forall i,List.In i[64;192] ->Y0W i)by(intros i[<-|[<-|[]]];unfold Y0W;cbn;intuition lia).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall i,List.In i[64;192] ->Yl ended child i=Yl u child i).
{ intros u Edge E i J;exact(YdZz en u ended child msg rv i Me Ev Cells Fr Link Size(Safe i J)(Orders i J)Edge E). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exists 0;split;[now left|split];[unfold Ybw;rewrite(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End 64 ltac:(cbn;auto));lia|exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End 192 ltac:(cbn;auto))].
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
pose proof(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as Final.
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YdeF copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&fee&Fee&Debit&Spill).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Z input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Below:forall j,List.In j[64;192] ->scratchStart<=w2n(child+n2w j)%w).
{ intros j[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Suffix:forall j,List.In j[64;192] ->Yl ended child j=Yl warmed child j).
{ intros j J;rewrite(Final j J);change(Yl(Yj end_arm)child j=Yl warmed child j);rewrite Frame,Eq,Back;change(Yl z child j=Yl warmed child j).
rewrite(Yda0 en post z child msg j Me Ev Cells Fr Link Size(Safe j J)AtStores Done).
unfold Yl;apply Wcode;right;exact(conj(Below j J)(Orders j J)). }
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall j,List.In j[64;192] ->Yl copied child j=Yl gate child j).
{ intros j J;unfold Yl;apply Wcopy;right;change(w2n Yy)with scratchStart in Hi.
pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey).
change(w2n Yy)with scratchStart in Limit;pose proof(Below j J);lia. }
exists fee;split;[now right|split].
+unfold Ybw in*;rewrite(Suffix 64 ltac:(cbn;auto)),<-(Copy 64 ltac:(cbn;auto));exact Debit.
+rewrite(Suffix 192 ltac:(cbn;auto)),Spill;exact(Copy 192 ltac:(cbn;auto)).
Qed.
End Qakn.
Module Qako.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qbr QaG FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qak Qc9.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU Qr7 Qbe QacG Qam.
Import Q0d Q9u QaMo QoG QacC QJn Qjf QacI Qam Qc9 Qbr Qa2.
Lemma YdeH {F}(s t:state 64 F)child n err:mapped s ->YH child ->YF s child ->n<dimword 64 ->evaluate(Yd73 n,s)=(Some(Exception(strlit "EvmErr")err),t) ->Ybw s child 64<n.
Proof.
intros M Fr Ev Fit E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(rewrite(proj1 M);exact(gas_fee_lookup false)).
destruct(Yd78 s t(strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(Yh guestFn_charge_gas)_ err Fn eq_refl E)as(z&Call&_).
set(en:=unary_entry s(strlit "amount")(n2w n))in*.
destruct(Yl s child 64)as[bal]eqn:Bal.
pose proof(Yfl en child 64 bal Ev(Ycr s child 64 M Fr ltac:(lia)eq_refl)Bal)as Read.
rewrite evaluate_eqn in Call;cbn[Yh guestFn_charge_gas body evaluate_body]in Call.
unfold Yhb,Ybc,YfP in Read;rewrite Read in Call;destruct(bool_decide _)in Call;[|discriminate].
lazymatch type of Call with context[evaluate(Seq ?p ?q,?st)]=>set(stage:=st)in*;destruct(evaluate(Seq p q,stage))as[r last]eqn:Run in Call;injection Call as ->_;pose proof(YcNo p q stage last err(proj1 M)(Yd77 q eq_refl)Run)as Guard end.
assert(B:Ya stage(strlit "gl")bal/\Ya stage(strlit "amount")(n2w n))by(unfold stage,en,unary_entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct B as(G&Cost);rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite G,Cost in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
unfold Ybw;rewrite Bal;rewrite w2n_n2w,N.mod_small in Guard by exact Fit.
destruct(N.ltb_spec(w2n bal)n);[assumption|];cbn in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;discriminate.
Qed.
Lemma YdeI {F}(copied last:state 64 F)err child:mapped copied ->YH child ->YF copied child ->evaluate(YlD,copied)=(Some(Exception(strlit "EvmErr")err),last) ->Ybw copied child 64<3000.
Proof.
intros M Fr Ev Run;pose proof(proj1 M)as C;rewrite(proj1 cold_access_shape)in Run.
destruct(Yd6j _ _ _ _ _ _ _ _ _ _ C(Yip(strlit "is_warm_address")eq_refl) (reached_root _ copied)Run)as(vs&b&ls&rt&v&z&fin&Args&Look&_&Test&_&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Cm:code mid=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(YcNo _ _ mid fin err Cm(Yd77 Yki eq_refl)Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Em:YF mid child)by(unfold YF;rewrite(f_equal snd Data:globals mid=globals copied);exact Ev).
assert(Vm:mapped mid)by(split;[exact Cm|change(memaddrs z=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Test));exact(proj2 M)]).
assert(Eq:Ybw mid child 64=Ybw copied child 64)by(unfold Ybw,Yl;rewrite(f_equal fst Data:memory mid=memory copied);reflexivity).
destruct(negb _)in Branch.
- pose proof(YdeH mid fin child 100 err Vm Fr Em ltac:(change(100<18446744073709551616);lia)Branch);lia.
- pose proof(YdeH mid fin child 3000 err Vm Fr Em ltac:(change(3000<18446744073709551616);lia)(YcNo _ _ mid fin err Cm(Yd77 delegated_warm eq_refl)Branch));lia.
Qed.
End Qako.
Module Qakp.
Import Qaa.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qac QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qac QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qdw Qhl Qaa Qm6 QacU Qap Ql4 QMR Qbe Qa2 Qako.
Theorem YdeJ {F}(gate ended:state 64 F)child rv bs tx msg fence first owns:mapped gate ->YH child ->YaV gate bs tx msg fence first owns ->YdH gate child msg ->evaluate(Yf1,gate)=(YdZ true rv,ended) ->Ybw gate child 64<3000.
Proof.
intros M Fr G Handle Run.
destruct(YJM gate ended true rv bs tx msg fence first owns M G Run)as[(Bad&_)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)];[discriminate|].
destruct(YNJ gate copied child bs tx msg fence first owns key stop Fr G Handle Obs)as(tab&Ec&_).
pose proof(YdeI copied last rv child(path_mapped _ _ _ _ M Where)Fr Ec Rest)as Bound.
pose proof G as(hp&old&fresh&warm&Hptr&_).
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
unfold Ybw,Yl in*;rewrite Wcopy in Bound;[exact Bound|right].
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey).
change(w2n Yy)with scratchStart in Limit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qakp.
Module Qakq.
Import QaD Qai Qaa.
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
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q2i Q7f QOm QDF QMR Qcu QFM QoG Qln Qakn Qa2 Q9p Qakp.
Theorem YdeK input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w -> (forall j,List.In j[64;192] ->YgY en(child+n2w j)%w) ->evaluate(YaN,en)=(YdZ raised rv,ended) ->if raised then Ybw en child 64<3000 else exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybw ended child 64+fee=Ybw en child 64/\Yl ended child 192=Yl en child 192.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Orders Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ raised rv,last))in Eval.
destruct(YGW raised YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ destruct raised;[exact(Yd6w _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)|];exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct raised.
- pose proof(YdeJ gate z child rv bs tx msg fence first base(path_mapped _ _ _ _ Me Site)Fr Gg Handle R)as Short.
unfold Ybw,Yl in Short;rewrite Obs in Short;[exact Short|right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|apply Orders;cbn;auto]].
- destruct(YdeG input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Orders Handle R)as(fee&Fee&Debit&Spill).
assert(Origin:forall j,List.In j[64;192] ->Yl gate child j=Yl en child j).
{ intros j J;unfold Yl;apply Obs;right;split;[destruct J as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact(Orders j J)]. }
assert(E:memory ended=memory z).
{ change(memory(Yj ended)=memory z);now rewrite Final,Exit,Z. }
exists fee;split;[exact Fee|split].
+unfold Ybw in*;unfold Yl at 1;rewrite E;rewrite<-(Origin 64 ltac:(cbn;auto));exact Debit.
+unfold Yl at 1;rewrite E;change(Yl z child 192=Yl en child 192);rewrite Spill;exact(Origin 192 ltac:(cbn;auto)).
Qed.
End Qakq.
Module Q9q.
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
Import QT QN QU Qam QZ QaK QaA Qap QaG QaZ Qao Qay Qfe Qbe Qix Qa4 Qd1 QBT QaY QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YdeL:=discard "memcpy"[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")].
Definition YdeM:prog 64:=Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 152)])(Var Local(strlit "n")).
Definition YdeN:=Seq YdeM(panLang.Return(panLang.Const(n2w 0))).
Definition YdeO:=Seq YdeL YdeN.
Definition YdeP:=match Yh guestFn_set_retdata with Seq _ p=>p|_=>panLang.Skip end.
Definition YdeQ:=match YdeP with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Example retdata_tail_site:YdeP=Dec(strlit "cap")One(Ybc(strlit "ev")216) (Dec(strlit "dst")One(Ybc(strlit "ev")144)(Seq YdeQ YdeO)).
Proof. reflexivity. Qed.
Example retdata_publish_quote:YaEB YA 0 YdeN=Some 8.
Proof. vm_compute;reflexivity. Qed.
Theorem YdeR {F}(s t:state 64 F)ev dst len rv k:code s=Yi ->YF s ev ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->evaluate(YdeO,s)=(Some(panSem.Return rv),t) ->source_work YA YdeO s=Some k ->k<=51+96*(w2n len/8+w2n len mod 8) /\ (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yl t ev 152=Word len/\ (forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev D N Fit Room E W.
destruct(YaaS _ _ _ _ _ _(fun st en v Run=>YnG YdeL eq_refl st en v Run)E W)as(u&i&j&Copy&I&Rest&J& ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)as Cu.
pose proof(Qfe.copy_call_range s u(Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))dst(w2n len)C D ltac:(rewrite n2w_w2n;exact N)Fit Room Copy)as Bytes.
pose proof(Qix.YaZ3 s(Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))(w2n len)C ltac:(rewrite n2w_w2n;exact N)Fit None u i Copy ltac:(discriminate)I)as Price.
pose proof(YMb YA 0 YdeN 8 retdata_publish_quote u j Cu J)as Tail.
assert(Keys:forall key,FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intro key;exact(YbU key _(YbM key 3)YdeL ltac:(vm_compute;reflexivity)s u None C Copy). }
destruct(Yy4 _ _ _ _ Copy)as(Loc&_).
destruct(Yc4 _ _ _ _ _ _ Rest)as(v&Put&End).
apply Yqg in End;subst t.
destruct(Ybr _ _ _ _ Put)as(_&G).
assert(Eu:YF u ev)by(unfold YF;rewrite Keys;exact Ev).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Loc;exact N).
destruct(YbT u v _(Var Local(strlit "n"))_ len(YdQ u _ ev 152 Eu)Nu Put)as(_&Len&Other).
split;[change(i<=4+(38+96*(w2n len/8+w2n len mod 8)))in Price;lia|].
cbn[empty_locals set_locals globals memory];split;[intro key;rewrite G;apply Keys|split;[exact Len|intros a Out Miss;rewrite Other by exact Miss;apply Bytes;exact Out]].
Qed.
End Q9q.
Module Qakr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qbr Qap.
Import lemmas.
Import QaY Qr7 Qfe Qbe.
Lemma YdeS {F}(s t:state 64 F)ev rec tail dst src len base n:code s=Yi ->Ykn ev rec tail ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->w2n base+n<=w2n rec ->evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo D N Before Run a A;pose proof(proj1(Yaz6 _ _ _ Geo))as Room.
pose proof(proj1(proj2 Geo))as Gap.
apply(copy_call_range s t dst src len base n C D N ltac:(lia)ltac:(lia)Run);right.
lia.
Qed.
End Qakr.
Module QSh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QaC Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab QaC.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Que Qap Qam.
Import lemmas.
Import Qr7 Qa3C Qdd QmZ QzB QaC Qfe Qbe.
Definition Yyr {F}(s:state 64 F)(floor roof:N):=exists size,Ya s(strlit "out_size")size/\forall len,eval s(YlN 128)=Some(ValWord len) ->let copied:=N.min(w2n size)(w2n len)in copied=0 \/exists base off,eval s(Ybc(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off/\ floor<=w2n(base+off)%w/\w2n(base+off)%w+copied<=roof.
Theorem YdeT {F}(s t:state 64 F)floor roof:code s=Yi ->roof+32<dimword 64 ->Yyr s floor roof ->evaluate(YtP,s)=(None,t) ->forall a,w2n a+8<=floor \/roof<=w2n a ->memory t a=memory s a.
Proof.
intros C Fit(size&Size&Window)Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");YlN 128]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(YlN 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(YgT _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(YadZ true)in Look.
pose proof(Yadb true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yada in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCM F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YSh true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Mem:memory st=memory s)by exact(f_equal(@memory 64 F)Same).
assert(Fr:Yj st=Yj s)by exact Same.
assert(A:Ya st(strlit "actual")actual)by(unfold Ya,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite Yadc;reflexivity).
specialize(Window len eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;rewrite A in Body;cbn[ValWord word_cmp]in Body.
destruct(decide(actual=n2w 0))as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base&off&Base&Off&Lo&W)].
+change(N.min(w2n size)(w2n len)=0)in Z;rewrite Z in Bound;exfalso;apply NZ;rewrite<-(n2w_w2n actual);f_equal;lia.
+assert(Here:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ybc(strlit "ev")24)=Some(ValWord base))by(change(eval(Yj st)(Ybc(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=Yi)by(change(code(Yj st)=Yi);rewrite Fr;exact C).
pose proof(YaKz st(Ybc(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Here)as Dst.
intros a I;change(memory u a=memory s a);rewrite<-Mem.
apply(Qfe.copy_call_range st u _(Ybc(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w(w2n actual)Cs Dst);[rewrite n2w_w2n;exact A|lia|lia|exact Body|lia].
Qed.
End QSh.
Module Q8u.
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
Import QT QN QU Qam Que QZ Qap QaG Qao Qay Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qa1 Q9q QpT QqT Qam Qy1.
Definition YdeU:exp 64:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)).
Definition YdeV:exp 64:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "n")).
Lemma YdeW {F}(s:state 64 F)g yes q k:eval s g=Some(ValWord(n2w 0)) ->source_work YA q s=Some k ->source_work YA(Seq(If g yes panLang.Skip)q)s=Some(3+operand_steps g+k).
Proof.
intros G W;assert(Skip:evaluate(If g yes panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. }
rewrite YaO;cbn[work_layer];rewrite Skip,G.
change(Yix 1(Yn4(Some((1+operand_steps g)+1))(work_layer YA(source_work YA)q s))=Some(3+operand_steps g+k)).
rewrite<-YaO,W.
change(Some(1+((1+operand_steps g+1)+k))=Some(3+operand_steps g+k));f_equal;lia.
Qed.
Theorem YdeX {F}(s t:state 64 F)ev dst cap len rv k:code s=Yi ->YF s ev ->Ya s(strlit "n")len ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybc(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->source_work YA(Yh guestFn_set_retdata)s=Some k ->k<=73+96*(w2n len/8+w2n len mod 8) /\ (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yl t ev 152=Word len/\ (forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
assert(Z:eval s YdeU=Some(ValWord(n2w 0))).
{ cbn[YdeU eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
lazymatch type of E with _=>change(evaluate(Seq(If YdeU YcNl panLang.Skip)YdeP,s)=(Some(panSem.Return rv),t))in E end.
apply(YaYy _ _ _ _ _ _ Z)in E.
rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c&a&EC&R& ->).
rewrite Cap in EC;injection EC as<-.
set(sc:=set_var(strlit "cap")(ValWord cap)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d&b&ED&Run& ->).
change(eval s(Ybc(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as<-.
set(sd:=set_var(strlit "dst")(ValWord dst)sc)in*.
assert(D:Ya sd(strlit "dst")dst/\Ya sd(strlit "n")len/\Ya sd(strlit "cap")cap)by(unfold sd,sc,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(D&N' &B).
assert(G:eval sd YdeV=Some(ValWord(n2w 0))).
{ cbn[YdeV eval];rewrite B,N';cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_ge _ _)Reuse);reflexivity. }
apply(YaYy _ _ YdeV _ _ _ G)in Run.
destruct(Yaz YA YdeO sd)as(j&J).
destruct(YdeR sd b ev dst len rv j C Ev D N' Fit Room Run J)as(Price&Results).
split;[|exact Results].
unfold YdeQ,YdeP in Run||idtac.
let yes:=eval cbv[YdeQ YdeP Yh guestFn_set_retdata body]in YdeQ in lazymatch yes with If _ ?a _=>pose proof(YdeW sd YdeV a YdeO j G J)as EJ end.
change(source_work YA(Seq YdeQ YdeO)sd=Some(6+j))in EJ.
destruct(Yaz YA YdeP s)as(h&H).
assert(PriceH:h=10+(6+j)).
{ rewrite retdata_tail_site in H.
destruct(YXL _ _ _ _ _ _ _ _ E H)as(c&x&v&EC&R1&V& ->);rewrite Cap in EC;injection EC as<-.
destruct(YXL _ _ _ _ _ _ _ _ R1 V)as(d&y&w&ED&R2&W2& ->).
change(eval s(Ybc(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as<-.
change(source_work YA(Seq YdeQ YdeO)sd=Some w)in W2;rewrite EJ in W2;injection W2 as<-;change(5+(5+(6+j))=10+(6+j));lia. }
lazymatch type of W with _=>change(source_work YA(Seq(If YdeU YcNl panLang.Skip)YdeP)s=Some k)in W end.
lazymatch type of W with context[If _ ?yes _]=>pose proof(YdeW s YdeU yes YdeP h Z H)as K end.
rewrite K in W;injection W as<-;change(6+h<=73+96*(w2n len/8+w2n len mod 8));lia.
Qed.
Import QCd QkZ.
Theorem YdeY {F}(s t:state 64 F)ev dst cap len k:code s=Yi ->YF s ev ->eval s(YlN 128)=Some(ValWord len) ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybc(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->evaluate(Yqd,s)=(None,t) ->source_work YA Yqd s=Some k ->k<=82+96*(w2n len/8+w2n len mod 8) /\ (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yl t ev 152=Word len/\ (forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
destruct(YCb _ _ _ _ _ E W)as(vs&pc&ls&sh&rv&z&j&Args&Look&Body&J& -> & ->).
change(extra.OPT_MMAP(eval s)[YlN 120;YlN 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(YlN 120))as[v|]eqn:P in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YdeX en z ev dst cap len rv j C Ev eq_refl Cap Dst NZ Reuse Fit Room Body J)as(Price&Frame)end.
split;[change(9+j<=82+96*(w2n len/8+w2n len mod 8));lia|exact Frame].
Qed.
End Q8u.
Module Qaks.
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
Import QT QN QU Qam QZ QaK Qap QaG QaZ Qbe QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Q9q Qam Qaa Q8u QgM Qad Qae.
Definition YdeZ:prog 64:=panLang.Call(Some(Some(Local,strlit "dst"),None))(strlit "alloc") [QU.increment(strlit "n")(n2w 8)].
Definition Ydea i k:prog 64:=panLang.Store(YfP(strlit "ev")i)(Var Local k).
Definition Ydeb hp len:=Yac hp(len+n2w 8)%w.
Theorem Ydec {F}(s t:state 64 F)hp len:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->w2n len+32<dimword 64 ->evaluate(YdeZ,s)=(None,t) ->let stop:=Ydeb hp len in Ya t(strlit "dst")hp/\ Ya t(strlit "n")len/\ memory t=memory s/\ globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n Yy.
Proof.
intros C HP Lim Len Fit E stop;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&sh&out&u&Args&L&Call& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Ybj s _ _ _ Len)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en u(len+n2w 8)%w out C eq_refl Call)as(base&P&Ext&Max& -> &Mem&G)end.
change(Yn s base)in P;unfold Yn in P,HP;rewrite HP in P;injection P as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len|].
split;[exact Mem|split;[exact G|specialize(Ext Lim);rewrite Yq in Ext by lia;unfold stop,Ydeb;lia]].
Qed.
Example retdata_grow_shape:YdeQ=If YdeV(Seq YdeZ(Seq(Ydea 144(strlit "dst"))(Ydea 216(strlit "n"))))panLang.Skip.
Proof. reflexivity. Qed.
Theorem Yded {F}(s t:state 64 F)ev hp len cap:code s=Yi ->YF s ev ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->Ya s(strlit "cap")cap ->w2n cap<w2n len ->w2n len+32<dimword 64 ->w2n ev+280<=dimword 64 ->evaluate(YdeQ,s)=(None,t) ->let stop:=Ydeb hp len in globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n Yy/\ Ya t(strlit "dst")hp/\Ya t(strlit "n")len/\ Yl t ev 144=Word hp/\Yl t ev 216=Word len/\ (forall a,a<>(ev+n2w 144)%w ->a<>(ev+n2w 216)%w ->memory t a=memory s a).
Proof.
intros C Ev HP Lim N Cap Small Fit Room E stop.
assert(G:eval s YdeV=Some(ValWord(n2w 1))).
{ cbn[YdeV eval];rewrite Cap,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_lt _ _)Small);reflexivity. }
rewrite retdata_grow_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn iota in E.
destruct(Ya5 _ _ _ _ E)as(u&Alloc&Stores).
destruct(Ya5 _ _ _ _ Stores)as(v&Ptr&Count).
destruct(Ydec s u hp len C HP Lim N Fit Alloc)as(D&Nu&Mu&Gu&Bounds).
assert(Eu:YF u ev)by(unfold YF;rewrite Gu,FLOOKUP_UPDATE;exact Ev).
destruct(YbT u v _(Var Local(strlit "dst"))_ hp(YdQ u _ ev 144 Eu)D Ptr)as(_&P&Other).
destruct(Ybr _ _ _ _ Ptr)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;rewrite Gv;exact Eu).
assert(Nv:Ya v(strlit "n")len)by(unfold Ya;rewrite Lv;exact Nu).
destruct(YbT v t _(Var Local(strlit "n"))_ len(YdQ v _ ev 216 Ev')Nv Count)as(_&S&Other').
destruct(Ybr _ _ _ _ Count)as(Lt&Gt).
split;[now rewrite Gt,Gv,Gu|split;[exact Bounds|]].
split;[unfold Ya;rewrite Lt,Lv;exact D|split;[unfold Ya;rewrite Lt;exact Nv|]].
split;[unfold Yl;rewrite Other';[exact P|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|].
split;[exact S|intros a X Y;now rewrite Other',Other,Mu by assumption].
Qed.
End Qaks.
Module Qakt.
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
Import QT QN QU Qam Que QZ QaA Qap QaG Qao Qay Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qa1 Q9q QpT QqT Qam Qaa Q8u QgM Qad Qae QcL Qaks QCd QkZ Qby.
Import alignment.
Definition Ydee {F}(s t:state 64 F)ev hp len:=let stop:=Ydeb hp len in(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s|+(strlit "heap_ptr",ValWord stop))key) /\ w2n hp+w2n len+8<=w2n stop<=w2n Yy/\ Yl t ev 144=Word hp/\Yl t ev 152=Word len/\Yl t ev 216=Word len/\ (forall a,(w2n a+8<=w2n hp \/w2n hp+w2n len<=w2n a) -> (forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
Theorem Ydef {F}(s t:state 64 F)ev hp len cap rv:code s=Yi ->YF s ev ->Yn s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "n")len ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Ydee s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
assert(NZ:len<>n2w 0)by(intro Eq;subst len;change(w2n cap<0)in Grow;lia).
assert(Z:eval s YdeU=Some(ValWord(n2w 0)))by(cbn[YdeU eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(evaluate(Seq(If YdeU YcNl panLang.Skip)YdeP,s)=(Some(panSem.Return rv),t))in E.
apply(YaYy _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c&x&EC&R& ->);rewrite Cap in EC;injection EC as<-.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d&b&_&Body& ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YdO YdeQ YdeO entry b rv(fun a b v Run=>YiM YdeQ eq_refl a b _ Run)Body)as(u&Put&Tail).
assert(B:Ya entry(strlit "n")len/\Ya entry(strlit "cap")cap)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(Yded entry u ev hp len cap C Ev H Lim(proj1 B)(proj2 B)Grow Fit Room Put)as(G&Bound&D&Nu&Ptr&Size&Before).
assert(Eu:YF u ev)by(unfold YF;rewrite G,FLOOKUP_UPDATE;exact Ev).
destruct(Yaz YA YdeO u)as(k&W).
destruct(YdeR u b ev hp len rv k(eq_trans(evaluate_code_invariant _ _ _ _ Put)C)Eu D Nu Fit ltac:(pose proof(w2n_lt(Ydeb hp len));lia)Tail W)as(_&Keys&Len&After).
assert(Slots:forall i,List.In i[144;216] ->Yl b ev i=Yl u ev i).
{ intros i[<-|[<-|[]]];apply After;try(right;rewrite Yq by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Ydee;split;[intro key;cbn[set_locals globals];rewrite Keys,G;reflexivity|split;[exact Bound|]].
split;[change(Yl b ev 144=Word hp);rewrite Slots by(cbn;auto);exact Ptr|split;[exact Len|]].
split;[change(Yl b ev 216=Word len);rewrite Slots by(cbn;auto);exact Size|].
intros a Out Away;change(memory b a=memory entry a);rewrite After by(auto;apply Away;cbn;auto);apply Before;apply Away;cbn;auto.
Qed.
Theorem Ydeg {F}(s t:state 64 F)ev hp len cap:code s=Yi ->YF s ev ->Yn s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n ev ->w2n ev+280<=dimword 64 ->eval s(YlN 128)=Some(ValWord len) ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(Yqd,s)=(None,t) ->Ydee s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
destruct(Yaz YA Yqd s)as(k&W).
destruct(YCb _ _ _ _ _ E W)as(vs&pc&ls&sh&rv&z&j&Args&Look&Run&J& -> &_).
change(extra.OPT_MMAP(eval s)[YlN 120;YlN 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(YlN 120))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(Ydef en z ev hp len cap rv C Ev H Lim High Room eq_refl Cap Grow Fit Run)end.
Qed.
End Qakt.
Module Qaku.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qaz QD1 Qhl Qat QbE Qbh Qa9 QcU QaD Qaj4 Qul QlN QcF Qfu Qgo Qbm QUw Qbi Qec Q8X QaJ.
Lemma Ydeh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop(blk:bool)spec item:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->List.In spec(if blk then block_rows++[YaL]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yo item) ->YaT s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yo item) /\YaT t stop item.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaU s base)(if blk then block_rows++[YaL]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybv s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Yba s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i Hi;apply Yq;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell| |]].
+unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in*;destruct blk;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(YrR t hp stop q Grow);apply(Yfc s t hp q R Dom Byte).
assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(YcE s hp _ _ _ _ Contents Base Str b len Seg)as(_&_&Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart;lia.
Qed.
Theorem Ydei {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygz s tx(YE bs) ->Yb0 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->Ygz t tx(YE bs) /\Yb0 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ydeh s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Ydeh s t bs pl rows n bo arr tx log builder msg fence first hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Ydeh s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qaku.
Module Qj6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QeU Qajt Qbv QakT Qaku Qbh Qdu.
Lemma YVZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yff s bs pl rows n bo arr tx log builder msg fence first -> (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt&Cache&Idx) &Handles)Keys D B Keep.
pose proof Rt as(hp&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
assert(P:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[split;[apply(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(Ydei s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]]|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;rewrite W;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
End Qj6.
Module Qakv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf QbI QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ Qag ProtectedGlobal.
Import Qdu Qfh Qmy QaV Qnw QnV Qka Qa7 Qj6 QeU.
Lemma Ydej {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first:Ydz Yd3m f=true ->mapped s ->YF s ev ->YH ev ->Yff s bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&Look&_);rewrite(proj1 M)in Look.
pose proof(Yx9 _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Yd3l ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YDT p en ev _ _ addr(proj1 M)Ev(YA1 _ _ Globals) (Yx9 _ _ Calls)Check Away)as Safe.
exact(Yh0 p en addr(proj1 M)Safe(p,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(YCw k _ Closed s f args p ls rt(proj1 M)Enter Name)as Bdy.
exact(Yao _ _ Closed(p,en)(proj1 M)Bdy r t Run).
- intros addr H;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply Yrv;try exact Fr;lia.
Qed.
Lemma Ydek {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YF s ev ->YH ev ->Yff s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YEV s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
exact(proj2(proj2(YGT s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YR8 s t tag exn(proj1 M)Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YEV s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read);now rewrite(proj1(YGT s t ev sp rv Ev Read Run)).
+now rewrite(f_equal snd(YR8 s t tag exn(proj1 M)Run):globals t=globals s).
- intros addr H;apply Keep;apply Yrv;try exact Fr;lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf QbI QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ Qag ProtectedGlobal.
Import Qdu Qfh Qmy QaV Qnw QnV QEN Qka Qhi Qes Qap Qa7.
Lemma Ydel {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
{ intros k In;exact(globals_check_sound k _(Yuj k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run). }
all:destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Yrv;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(Yd9C s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qakv.
Module QrX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu Qak Qac Qfa Qbo Qaj Qm7 Qob QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct QyM QeU Qakv.
Definition YeN {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=Ya9 s ev rec/\Yff s bs pl rows n bo arr tx log builder msg fence first.
Lemma YkO {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Yj t=Yj s ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Frame(Stack&G).
assert(E:Yx t=Yx s)by(change(Yx(Yj t)=Yx(Yj s));now rewrite Frame).
split;[exact(YiU s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))].
Qed.
Lemma Ydem {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(Stack&G);split;[exact(YiU s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E D B)].
Qed.
Lemma Ysa {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(stmt,s)=(r,t) ->YaX r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>YeN x ev rec bs pl rows n bo arr tx log builder msg fence first).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>Ydem x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(YvW stmt s P Transport _(Yqm stmt s P Transport YcN _ M fuel)M stmt Static s r t(reached_root _ _)Live Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Ydej x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ydek(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(Ydel(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
End QrX.
Module Qakw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QeU Qajt Qbv QakT Qaku Qbh Qby.
Lemma Yden {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yff s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt&Cache&Idx) &Order) [H P Al Span BG TG D B Old].
pose proof Rt as(h&_&_&_&Ph&_&_&_&_&_&Top&End&_).
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
split;[split;[eapply YXQ;eassumption|apply(Ydei s t bs pl rows n bo arr tx log builder msg fence first hp stop Rt H P(proj1 Span)Cache Idx D B);auto]|].
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Old;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End Qakw.
Module QeR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaD Qbm Qdq Qbi Qau Qat Qbh QaJ QaT Qae Qa9 QbE Qa0 Qad.
Open Scope N_scope.
Definition Yi1 bs tx msg(items:list table_instance) (a:word 64):=YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/exists r b len,List.In r items/\YV r b len/\YD b len a.
Definition Yhe {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=let owns:=YS bs pl rows n bo arr tx log builder fence first in Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\List.Forall2(YaU s tx)tx_rows fresh/\ List.Forall2(YaU s msg)message_access_rows warm/\ Ydn s hp owns((old++fresh)++warm) /\List.NoDup(map Yo((old++fresh)++warm)) /\ forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma Ysg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Stop Al Span BG TG Dom Byte Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Lemma YuH {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp.
Proof.
intros(H&Al&Lim&Block&Tx&Msg&Top&End&_&_&_&_&_&Group&_)a[B|[T|[M|(r&b&len&I&Seg&W)]]];unfold YD in*;try lia.
destruct(proj1(proj1 Group r I))as(Base&Width&Stride&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Limit);lia.
Qed.
End QeR.
Module Qakx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qaz QD1 Qhl Qat QbE Qa9 QcU Qaj4 Qul QlN QcF Qfu Qgo Qbm QUw Qbi Qec Q8X QeR Qau.
Lemma Ydeo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In spec(if blk then block_rows++[YaL]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yo item) ->YaT s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yo item) /\YaT t stop item.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Member base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaU s base)(if blk then block_rows++[YaL]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybv s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Yba s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YrR t hp stop q Grow);apply(Yfc s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len;auto.
Qed.
Theorem Ydep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygz s tx(YE bs) ->Yb0 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a) ->Ygz t tx(YE bs) /\Yb0 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ydeo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Ydeo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Ydeo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
Lemma Ydeq bs tx msg old fresh warm a:Yi1 bs tx msg(old++fresh)a ->Yi1 bs tx msg((old++fresh)++warm)a.
Proof. intros[H|[H|[H|(r&b&len&In&Seg&Cell)]]];[left;exact H|right;left;exact H|right;right;left;exact H|right;right;right;exists r,b,len;split;[apply in_or_app;auto|auto]]. Qed.
Lemma Yder {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In spec(if blk then block_rows++[YaL]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yo item) ->YaT s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yo item) /\YaT t stop item.
Proof.
intros Layout Member base Off Slot R Grow Dom Byte Keep.
exact(Ydeo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm blk spec item Layout Member Off Slot R Grow Dom Byte(fun a In=>Keep a(Ydeq bs tx msg old fresh warm a In))).
Qed.
Theorem Ydes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygz s tx(YE bs) ->Yb0 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Ygz t tx(YE bs) /\Yb0 t bs tx.
Proof.
intros Layout H P Grow Cache Idx Dom Byte Keep.
exact(Ydep s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout H P Grow Cache Idx Dom Byte(fun a In=>Keep a(Ydeq bs tx msg old fresh warm a In))).
Qed.
End Qakx.
Module QUO.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab Qau Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QeU Qajt Qbv QakT Qaku Qby QeR Qakx QaQ Qau.
Definition YZ9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yff s bs pl rows n bo arr tx log builder msg fence first.
Lemma YCH {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yff s bs pl rows n bo arr tx log builder msg fence first ->exists hp old fresh warm,YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm.
Proof. intro H;pose proof H as(((hp&old&fresh&warm&Rest) &_) &_);exists hp,old,fresh,warm;split;assumption. Qed.
Theorem Ydet {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ9 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(Layout& ((_&Cache&Idx) &Order))P Al Span BG TG D B Keep.
pose proof(Ysg s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout P Al Span BG TG D B Keep)as New.
pose proof Layout as(H&_&_&_&_&_&Top&End&_).
split;[exact New|split;[split;[exists stop,old,fresh,warm;exact New|exact(Ydes s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout H P(proj1 Span)Cache Idx D B Keep)]|]].
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
Definition Ydeu {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first hp:word 64)(old fresh warm:list table_instance):heap_assertion.
Proof.
refine {|cells:=Yi1 bs tx msg((old++fresh)++warm);holds:=fun m=>YZ9(set_memory m s)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm|}.
intros m m' Keep Layout;pose proof(proj1 Layout)as(H&Al&Lim&_).
exact(Ydet(set_memory m s)(set_memory m' s)_ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout H Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl Keep).
Defined.
End QUO.
Module Qaky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QdT QZ Qaa QbQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QdT QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QrX Qj6.
Lemma Ydev {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first:YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) -> (forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YMV a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yl in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
Qed.
End Qaky.
Module Qakz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO QaO Qbe.
Import asm.
Import lemmas.
Import QadD Q95 Qa1 Qbg Qc9 Qbr Qaky QrX.
Lemma Ydew {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yl s ev k=panSem.Word v ->eval s(Ybc(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Yfl s ev k v Ev);[apply(Ycr s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybc(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybc(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybc(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdBH(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdBJ s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdBI base sp i);set(pb:=YdBI base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdBH(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdBJ s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcSb _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcSb _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(Yc4 _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(Yc4 _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdBK base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdBK base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(Ydev s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (YkO s s6 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)WriteA)as Lu.
destruct(Ybr _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ydev u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(YkO z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qakz.
Module Qal0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ QaV Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx QL0 QaY Qc9 Qbr.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ybc(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import QrX Qakz.
Lemma Ydex {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "item")item ->Yl s ev 16=panSem.Word sp ->w2n item<w2n sp ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(swap_call,s)=(r,t) ->YaX r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YkO u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(Ydew en u ev rec(n2w 0)item sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YkO s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ydey {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "item")item ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Ysa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yil _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YkO x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ydex x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Flow).
*pose proof(Ydex x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Ysa swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End Qal0.
Module Qal1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QaV QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNX QNm Qbe QPk Qa7 QpL.
Import Qf8 QrX Qajh Qajt Qbv.
Theorem Ydez {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YSY,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V&C&B&Stack) &Ix).
pose proof Ix as((G&Cache&Idx) &Handles).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:YeN u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
assert(W:forall addr,w2n addr+8<=w2n hp ->memory u addr=memory s addr)by(intros;rewrite Outside by(left;assumption);now rewrite Mem).
assert(Key:Yet s bs tx Yy)by(left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]).
split;[exact(proj1(YdcG s u bs pl rows n bo arr tx log builder msg fence first hp Yy(proj1 Ix)Key Hp Gl ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)W))|].
pose proof G as(h&_&_&_&H&_&_&_&_&_&Top&Fin&_);unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Slots:forall j,j+8<=176 ->load_table(memory u)msg j=load_table(memory s)msg j)by(intros j Off;unfold load_table;rewrite W;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]).
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles. }
pose proof(Ysa YUk u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(Ydem z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qal1.
Module Qal2.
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
Import QaV Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNm Qbe Qa7 QaY Q1t Q20 Q28.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVn n)].
Import QL0 Qal1 QrX.
Lemma Ydf0 {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ysa(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Ysa(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
exact(Ydez u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ E M)Fr A Size Lu Run Good).
Qed.
Theorem Ydf1 {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(YbuF b Range)as L.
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
pose proof(Ydf0 en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A Size(YkO s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body G)as Lu.
apply(Ydem u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End Qal2.
Module Q9r.
Import QaH Qaa.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qbr Qh6 Qap Qsh QdX Qch QbQ Qby Qag QaG QeU Qj6.
Lemma Ydf2 {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yfq ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YczP s t ev rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k helpers _(YnY,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Q9r.
Module QYZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx QaV Qfa QgH QaF Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFX QrX Q9r.
Theorem Ydf3 {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->YeN z ev rec bs pl rows n bo arr tx log builder msg fence first) ->evaluate(Yz,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(YkO z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YkO z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YkO u t ev rec bs pl rows n bo arr tx log builder msg fence first End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(Ydf2 entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem Ydf4 {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(Ydf3 s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(Yl2 _ _ _ Path(Ya2 s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(Ysa leaf(Ya2 s op)z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(YkO s(Ya2 s op)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QYZ.
Module Qal3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU Qbe Qa7 Q1t QUv QDb Qw4 Qal0 Qal2 QYZ QrX.
Theorem Ydf5 {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdBO b Range)as L.
unfold QUv.routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdBQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdBQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdBS b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdBT b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ydey en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A(YkO s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body G)as Lu.
apply(Ydem u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem Ydf6 {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:YdCE b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold YdCE,YdBU in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A&B);apply N.leb_le in A,B.
apply(Ydf3 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(Ydf5 b(Ya2 s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first(conj A B)eq_refl M Fr(YkO s(Ya2 s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(Ydf4 s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
apply(Ydf3 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(Ydf1 b(Ya2 s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first(conj A B)eq_refl M Fr(YkO s(Ya2 s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Run Good).
Qed.
End Qal3.
Module QnA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbe Qa7 Qw4 QVB Qal3 QYZ QrX.
Definition Ydf7 {F}(s:state 64 F)(op:word 8):=YdCE(w2n op)=true \/(Yd9M(w2w op)=true/\eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem Ydf8 {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ydf7 s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Static|(Pop&Empty)]Fetch M Fr Low Gap Live Call;[exact(Ydf6 s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)|].
apply(Ydf3 s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya2 s(w2w op))in*.
pose proof(proj2(Yd9N en z(w2w op)r Pop eq_refl(proj1 M)Empty Run))as Eq.
exact(YkO s z ev rec bs pl rows n bo arr tx log builder msg fence first Eq Live).
Qed.
End QnA.
Module Qal4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork Qaj.
Import Parameters.
Import Qdz QU QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk.
Import QaH.
Import Qlx QKF QaZ QeG FrameIterationWork QfD QM9 Qgl Qm2 Qby.
Import Qag Qaj ProtectedGlobal.
Import QyM QeU Qj6.
Lemma Ydf9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoO,s)=(None,t) ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Run;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k[<-|[<-|[<-|[]]]];apply Keys;reflexivity.
- intros;now rewrite(YO6 _ _ Run).
Qed.
Theorem YdfA {F}(mid fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped mid ->Yff mid bs pl rows n bo arr tx log builder msg fence first ->Ya mid(strlit "done")(n2w 1) ->(forall ep,evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid) ->eval mid Yl5=Some(ValWord(n2w 1)) ->evaluate(Ybo,mid)=(None,fin) ->Yff fin bs pl rows n bo arr tx log builder msg fence first/\Ya fin(strlit "go")(n2w 0).
Proof.
intros M G Done Preserve Kind Finish.
change(evaluate(If YzP YIp panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya5 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya5 _ _ _ _ Rest)as(ep&Epi&Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep Yl5=Some(ValWord(n2w 1)))by(change(eval(Yj ep)Yl5=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold YWR in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
split;[|exact(YbMy ep fin Branch)].
apply(Ydf9 ep fin bs pl rows n bo arr tx log builder msg fence first);[change(mapped(Yj ep));rewrite Same;exact M| |exact Branch].
apply(lookup_handles_data mid ep bs pl rows n bo arr tx log builder msg fence first G);[change(Yx(Yj ep)=Yx(Yj mid));now rewrite Same|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)].
Qed.
End Qal4.
Module QTa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qaf Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qap Qac Qt4 QbS FrameIterationWork QaC Qaj.
Import Parameters.
Import QsM QvL QAA Qct QnA Qal4 QyM QeU.
Definition YdfB {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yff s bs pl rows n bo arr tx log builder msg fence first/\exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya9 s ev rec.
Lemma YNW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yj t=Yj s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E I;exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first I(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Theorem YdfC {F} root(s:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first:let L:=fun u=>YdfB u bs pl rows n bo arr tx log builder msg fence first in let G:=fun u=>Yff u bs pl rows n bo arr tx log builder msg fence first in mapped s -> (forall a b,reached root s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdD3 a ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached root s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> (~Ydf7 a op) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->forall x y j,reached root s YR x ->evaluate(YR,x)=(None,y) ->source_work YA YR x=Some j ->lower<=clock y ->L x ->G y/\(Yam Yap y=true ->L y).
Proof.
intros L G M Finish Other.
assert(Gf:forall x y:state 64 F,Yj y=Yj x ->G x ->G y)by(exact(fun x y=>YNW x y _ _ _ _ _ _ _ _ _ _ _ _)).
assert(Lf:forall x y:state 64 F,Yj y=Yj x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya9(Yj y)ev rec);now rewrite E]]]]. }
intros x y j At Iter Work Time Before.
destruct(YbN6 root s x y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- pose proof(Lf _ _ Frame Before)as Lm.
assert(Branch:G fin/\(Ya fin(strlit "go")(n2w 0) \/L fin)).
{ destruct(classic(YdD3 mid))as[(Kind&Clean)|Rest];[|exact(Finish _ _ Site Done End Time Rest Lm)].
pose proof(path_mapped _ _ _ _ M Site)as Mm.
assert(Epi:forall ep,evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ destruct Clean as[Ok|(w&Snap&Count)];intro ep;[exact(YdCm mid ep(proj1 Mm)Ok)|exact(YdD1 mid ep w(proj1 Mm)Snap Count)]. }
destruct(YdfA mid fin bs pl rows n bo arr tx log builder msg fence first Mm(proj1 Lm)Done Epi Kind End)as(Gend&Stop);split;[exact Gend|now left]. }
destruct Branch as(R& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+intro On;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybp(YaZ x)pc)in*.
pose proof(Lf x a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(Ydf7 a op))as[Test|Test];[|exact(Other a out op Site Fetch Test Body Time La)].
destruct La as(Ix&ev&rec&Fr&Low&Gap&Stack).
destruct(Ydf8 a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap(conj Stack Ix)Body)as(S&Io).
split;[exact Io|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
Theorem YdfD {F}(s:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first:let L:=fun u=>YdfB u bs pl rows n bo arr tx log builder msg fence first in let G:=fun u=>Yff u bs pl rows n bo arr tx log builder msg fence first in mapped s -> (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdD3 a ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> (~Ydf7 a op) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->forall x y j,reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YA YR x=Some j ->lower<=clock y ->L x ->G y/\(Yam Yap y=true ->L y).
Proof. exact(YdfC driver s lower bs pl rows n bo arr tx log builder msg fence first). Qed.
End QTa.
Module QL9.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW Qct Qes Qj6 QeU QaG QbQ.
Definition YX7 {F}(s:state 64 F)parent:=exists base sp cap,Yl s parent 8=Word base/\ Yl s parent 16=Word sp/\ Yl s parent 232=Word cap/\ w2n sp<=w2n cap/\ 0<w2n cap<=1024/\ scratchStart<=w2n base/\ w2n base+32*w2n cap<=w2n parent.
Lemma YdfE {F}(s:state 64 F)parent:Yhs s parent ->YX7 s parent.
Proof. intros(base&sp&cap&fp&top&A&B&C&D&E&H&J&_);exists base,sp,cap;tauto. Qed.
Lemma YdfF {F}(s t:state 64 F)parent: (forall i,List.In i[8;16;232] ->Yl t parent i=Yl s parent i) ->YX7 s parent ->YX7 t parent.
Proof.
intros Keep(base&sp&cap&A&B&C&Rest);exists base,sp,cap;rewrite !Keep by(cbn;auto);auto.
Qed.
Lemma YTf {F}(s:state 64 F)child rec parent previous bs pl rows n bo arr tx log builder msg fence first:Ya9 s child rec ->w2n child<=w2n parent ->YX7 s parent ->Yff s bs pl rows n bo arr tx log builder msg fence first ->let u:=YfY s parent previous in Ya9 u parent previous/\Yff u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(_&_&Empty&base0&sp0&cap0&fp&top&_&_&_&_&_&_&_&T&P&Low&Ord&High)Above(base&sp&cap&A&B&C&Bounds&Cap&Floor&Roof)Ix u.
assert(Keys:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros key Ev Cur;unfold u,YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- split;[unfold YF,u,YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold empty_word in*;rewrite Keys by discriminate;exact Empty|].
exists base,sp,cap,fp,top;rewrite !Keys by discriminate;repeat split;try assumption;try lia.
- apply(YVZ s u _ _ _ _ _ _ _ _ _ _ _ _ Ix);try reflexivity.
intros key[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
Import FrameIterationWork Qa3 QaH.
End QL9.
Module QYp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import QtL Qkz QVW QF7 Qadj.
Import FrameIterationWork Qa3 QaA Qab Qcs QeG Qgl QJ QN QT.
Import QgH Qa2.
Lemma YdfG {F}(s t:state 64 F)exn:code s=Yi ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(Yyh,s)=(None,t) ->exists err ls u rv,exn=ValWord err/\FLOOKUP ls(strlit "err")=Some(ValWord err) /\ evaluate(Yh guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\Yj t=Yj u.
Proof.
intros C Err Call;destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&b&ls&sh&rv&z&Args&L&Body&_& ->).
cbn[Yyh extra.OPT_MMAP eval]in Args;rewrite Err in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:A;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(Yayr _ _ Shape)as[err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body||reflexivity.
Qed.
End QYp.
Module Qal5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Que Qbr Qap Qam.
Import lemmas.
Import Qr7 Qbe Qa3C QmZ QzB QSh.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,Ya s(strlit "out_size")size/\ forall len,eval s(YlN 128)=Some(ValWord len) ->let copied:=N.min(w2n size)(w2n len)in copied=0 \/exists base off,eval s(Ybc(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off/\ w2n(base+off)%w+copied<=w2n rec.
Lemma copied_message_output {F}(s t:state 64 F)ev rec tail:code s=Yi ->Ykn ev rec tail ->output_window s rec ->evaluate(YtP,s)=(None,t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo(size&Size&Window)Run a High.
assert(Range:Yyr s 0(w2n rec)).
{ exists size;split;[exact Size|intros len Read;destruct(Window len Read)as[Z|(base&off&Base&Off&W)]]; [now left|right;exists base,off;auto 7 using N.le_0_l]. }
pose proof(proj1(Yaz6 _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
exact(YdeT s t 0(w2n rec)C ltac:(lia)Range Run a(or_intror High)).
Qed.
End Qal5.
Module Q9U.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Que.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QSh.
Lemma YdfH {F}(s:state 64 F)size(ev:word 64):Ya s(strlit "out_size")size -> (size=n2w 0 \/eval s(YlN 128)=Some(ValWord(n2w 0))) ->Yyr s scratchStart(w2n ev).
Proof.
intros Size Empty;exists size;split;[exact Size|intros len Read;left].
destruct Empty as[->|E];[change(N.min 0(w2n len)=0);apply N.min_0_l|rewrite E in Read;injection Read as<-;apply N.min_0_r].
Qed.
Import QAJ.
End Q9U.
Module Q7x.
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
Import QT QN QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Que.
Import QZ Qaa QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW Qj6 QaG.
Import FrameIterationWork.
Import QzB Qfx Qgu Qfa QrX Qaa QUR QCd QAJ QvD.
Lemma YdfI {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->eval s(YlN 128)=Some(ValWord(n2w 0)) ->evaluate(Yqd,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)Len Run.
destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(G&Keep).
destruct Fr as(FloorEv&Limit&_);change(w2n ev+280<=2965299200)in Limit.
assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Cells:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;rewrite G;exact Ev|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite G;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YVZ s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+intros;now rewrite G.
+intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Lo by lia;lia.
Qed.
Lemma YdfJ p:p=YAM \/p=YuE ->Yeo(effect_function YcN 1)(YBg p)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Q7x.
Module QDD.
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
Import QT QN QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ Qaa QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QcI QJ Qcs Qab QPW Qj6 QaG.
Import FrameIterationWork.
Import QrX Qaa QAJ QvD Qcf QUj Qa4 QbI Qag QZ.
Definition Yo9:prog 64:=Seq YVq YqQ.
Definition YdfK:=List.map strlit["incorporate_child_on_error";"credit_state_gas_refund";"min"].
Definition accounting_slots:list N:=[64;72;184;192].
Example accounting_footprint_check:forallb(YbOV(Ydz YdfK)accounting_slots)YdfK=true/\ forallb(preserves_key(strlit "ev")4)YdfK=true/\ bound_frame_writes(Ydz YdfK)accounting_slots Yo9=true/\YqZ Yo9=true.
Proof. vm_compute;auto. Qed.
Lemma Y7A {F}(s t:state 64 F)r key:code s=Yi ->evaluate(Yo9,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run;refine(Yao key(Ydz YdfK)_(Yo9,s)C _ r t Run);vm_compute;reflexivity.
Qed.
Lemma YNQ {F}(s t:state 64 F)ev r:code s=Yi ->YF s ev ->evaluate(Yo9,s)=(r,t) ->forall a,(forall i,List.In i accounting_slots ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C E Run a Apart;destruct accounting_footprint_check as(Calls&Keys&Writes&Check).
assert(Sep:YfJ Yo9 s a)by(exact(YbOU _ _ _ _ _ _ C E(YA1 _ _ Keys)(YbOW _ _ Calls)Writes Apart)).
exact(Yh0 Yo9 s a C Sep(Yo9,s)(reached_root _ _)Check r t Run).
Qed.
Theorem YdfL {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yo9,s)=(r,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(FloorEv&Limit&_) ((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YNQ s t ev r(proj1 M)Ev Run)as Keep.
pose proof(Y7A s t r)as All;assert(Keys:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intro k;exact(All k(proj1 M)Run)).
assert(Cells:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YVZ s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+intros;apply Keys.
+intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
Qed.
Import QvE.
Lemma Yqn {F} p q(s t:state 64 F)r: @YEX F p ->code s=Yi ->evaluate(Seq p q,s)=(r,t) -> (r=None \/exists x,r=Some(Exception(strlit "EvmErr")x)) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros Safe C Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[o|]u]eqn:P;[|eauto].
injection Run as<- <-;destruct Flow as[Bad|(exn& [= ->])];[discriminate|exfalso;exact(Safe s u exn C P)].
Qed.
End QDD.
Module Qal6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap.
Import lemmas.
Import Qr7 Qbe Qa3C QmZ Qao Qay QbM.
Lemma normal_bind_grades {F} name sh f es p(s t:state 64 F)k:evaluate(DecCall name sh f es p,s)=(None,t) ->source_work YA(DecCall name sh f es p)s=Some k ->exists vs b ls rt val z u i j,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YA b(set_locals ls(dec_clock s))=Some i/\ evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\ source_work YA p(set_var name val(set_locals(locals s)z))=Some j/\ k=YA(DecCall name sh f es p)+(i+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r as[| | | |val| |]|];try discriminate E.
destruct(_&&_)%bool;try discriminate E;destruct(evaluate(p,_))as[o u]eqn:P in E;injection E as ->End.
destruct(Yaz YA b(set_locals ls(dec_clock s)))as(i&I).
destruct(Yaz YA p(set_var name val(set_locals(locals s)z)))as(j&J).
rewrite I,J in W;injection W as<-;exists vs,b,ls,rt,val,z,u,i,j;repeat split;assumption.
Qed.
Import QAJ Qum.
Lemma YdfM {F} g p q(s:state 64 F)k m:eval s g=Some(ValWord(n2w 0)) ->source_work YA(If g p q)s=Some k ->source_work YA q s=Some m ->k=1+operand_steps g+m.
Proof.
intros G W M;rewrite YaO in W;cbn[work_layer]in W;rewrite G in W.
change(Yix(YA(If g p q))(work_layer YA(source_work YA)q s)=Some k)in W.
rewrite YaO in M;rewrite M in W;now injection W.
Qed.
End Qal6.
Module Qal7.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qao Qay Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW QAJ.
Import Qao Qay QbM FrameIterationWork Qpy.
Definition length_guard:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)):exp 64.
Lemma paid_early_exit {F} guard p no tail(s t:state 64 F)rv k:eval s guard=Some(ValWord(n2w 1)) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->source_work YA(Seq(If guard p no)tail)s=Some k ->exists j,source_work YA p s=Some j/\k=1+(1+operand_steps guard+j).
Proof.
intros T Exit W.
assert(Pick:evaluate(If guard p no,s)=(Some(panSem.Return rv),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite T;exact Exit. }
rewrite YaO in W;cbn[work_layer]in W;rewrite Pick,T in W.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in W;cbn iota in W;rewrite<-YaO in W.
destruct(Yaz YA p s)as(j&J);rewrite J in W;injection W as<-;exists j;auto.
Qed.
End Qal7.
Module QU4.
Import alist.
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
Import QT QN QU Que QaA Qap QQ Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qa1 Q9q QpT QqT Q8u Qtb Qum QCd QaDI QcL Qdd.
Lemma YdfN {F}(s t:state 64 F)len:mapped s ->Ya s(strlit "n")len ->evaluate(YdeL,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "n"))=Some(ValWord len))in N;rewrite N in Args.
destruct(eval s(Var Local(strlit "dst")))as[av|]in Args;try discriminate Args;destruct(eval s(Var Local(strlit "p")))as[src|]in Args;try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in*;auto).
destruct av as[[dst]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?en)=_=>apply(YbiC en z dst len rv M);[| |exact Call]end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YdfO {F}(s t:state 64 F)len rv:mapped s ->Ya s(strlit "n")len ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(decide(len=n2w 0))as[->|NZ];[change(0<=heapEnd+31);lia|].
assert(Z:eval s YdeU=Some(ValWord(n2w 0)))by(cbn[YdeU eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(evaluate(Seq(If YdeU YcNl panLang.Skip)YdeP,s)=(Some(panSem.Return rv),t))in E.
apply(YaYy _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c&a&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(d&b&_&Body& ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YdO YdeQ YdeO entry b rv(fun a b v Run=>YiM YdeQ eq_refl a b _ Run)Body)as(u&Grow&Tail).
destruct(YdO YdeL YdeN u b rv(YnG YdeL eq_refl)Tail)as(v&Copy&_).
apply(YdfN u v len(YI _ _ _ _ Grow M));[|exact Copy].
unfold Ya;rewrite(Yl4(strlit "n")YdeQ eq_refl entry u None Grow Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Theorem YdfP {F}(s t:state 64 F):mapped s ->evaluate(Yqd,s)=(None,t) ->exists len,eval s(YlN 128)=Some(ValWord len) /\ w2n len<=heapEnd+31.
Proof.
intros M E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_&_).
change(extra.OPT_MMAP(eval s)[YlN 120;YlN 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(YlN 120))as[v|]in Args;try discriminate Args.
destruct(eval s(YlN 128))as[x|]eqn:N;try discriminate Args.
destruct(YgT _ _ _ N)as(len& ->);injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exists len;split;[reflexivity|lazymatch type of Run with evaluate(_,?en)=_=>exact(YdfO en z len rv M eq_refl Run)end].
Qed.
End QU4.
Module QSY.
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
Import QT QN Qam Que QZ Qap QaG QQ Qao Qay Qfe Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qam Qc9 Qaa Q8u QgM Qad Qae Qaks QCd Qby.
Import alignment.
Import Qakt QeU Qct Qbr QUO QeR Qfe QaQ Qat.
Definition YdfQ {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=exists hp old fresh warm dst cap,YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yl s ev 144=Word dst/\Yl s ev 216=Word cap/\ w2n dst+w2n cap<=w2n hp/\ YiR(Yi1 bs tx msg((old++fresh)++warm)) (Yok(w2n dst)(w2n cap)).
Theorem YdfR {F}(s t:state 64 F)ev len cap bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Yff s bs pl rows n bo arr tx log builder msg fence first ->eval s(YlN 128)=Some(ValWord len) ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(Yqd,s)=(None,t) ->YdfQ t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Floor&Roof&_)Ev Ix Len Cap Grow Fit Run.
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&Layout).
pose proof(proj1 Layout)as(H&Ah&Lim&_).
change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(Ydeg s t ev hp len cap(proj1 M)Ev H Lim Floor ltac:(lia)Len Cap Grow Fit Run)as(Keys&Bounds&Ptr&Count&Alloc&Words).
set(stop:=Ydeb hp len)in*.
pose proof(YuH s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout))as Below.
exists stop,old,fresh,warm,hp,len;split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Ydet s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout);try assumption.
+unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+unfold stop,Ydeb,Yac;apply aligned_align.
+lia.
+now rewrite Keys,FLOOKUP_UPDATE.
+now rewrite Keys,FLOOKUP_UPDATE.
+intros a Live;specialize(Below a Live);apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by lia;lia].
- split;[exact Ptr|split;[exact Alloc|split;[lia|intros a Live[_ Hit];specialize(Below a Live);lia]]].
Qed.
Lemma YWg {F}(s:state 64 F)ev i w:mapped s ->YH ev ->YF s ev ->List.In i[144;216] ->Yl s ev i=Word w ->eval s(Ybc(strlit "ev")i)=Some(ValWord w).
Proof. intros M Fr Ev I Mem;apply(Yfl s ev i w Ev);[apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[]]];reflexivity||lia|exact Mem]. Qed.
Theorem YdfS {F}(s t:state 64 F)ev rec len cap bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya9 s ev rec ->YdfQ s ev bs pl rows n bo arr tx log builder msg fence first ->eval s(YlN 128)=Some(ValWord len) ->Yl s ev 216=Word cap ->len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->evaluate(Yqd,s)=(None,t) ->Ya9 t ev rec/\ YdfQ t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr(Ev&Cur& (empty&Empty) &base&sp&capacity&fp&top&A&B&C&Height&Cap&BaseFloor&End&Top&Fp&Low&Ord&High) (hp&old&fresh&warm&dst&saved&Layout&Dst&Size&Room&Disj)Len SC NZ Reuse Fit Run.
rewrite SC in Size;injection Size as<-.
pose proof(proj1 Layout)as(H&Al&Lim&_);pose proof Fr as(Floor&Roof&_).
change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(Yaz YA Yqd s)as(k&W).
destruct(YdeY s t ev dst cap len k(proj1 M)Ev Len(YWg s ev 216 cap M Fr Ev ltac:(cbn;auto)SC) (YWg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Reuse Fit ltac:(lia)Run W)as(_&Keys&Count&Words).
assert(Cells:forall i,List.In i[8;16;232;144;216] ->Yl t ev i=Yl s ev i).
{ intros i I;apply Words;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite ?Yq in*by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Cells 144 ltac:(cbn;tauto)),(Cells 216 ltac:(cbn;tauto));tauto].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Ydet s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption;try apply Keys.
+unfold Yn;rewrite Keys;exact H.
+lia.
+intros a Live;apply Words.
*specialize(Disj a Live);unfold Yok in Disj;lia.
*intro Eq;subst a;pose proof(YuH s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)_ Live)as Below.
rewrite Yq in Below by lia;lia.
Qed.
End QSY.
Module Qal8.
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
Import QT QN Qam Que QZ Qap QaG QQ Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qam Qaa QgM Qad Qae Qaks QCd Qby.
Import alignment.
Import Qakt Qakw QrX.
Theorem YdfT {F}(s t:state 64 F)ev rec len cap bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->eval s(YlN 128)=Some(ValWord len) ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(Yqd,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Floor&Roof&Al) ((Ev&Cur& (empty&Empty) &base&sp&capacity&fp&top&A&B&C&Height&Cap&BaseFloor&End&Top&Fp&Low&Ord&High) &Ix)Len Size Grow Fit Run.
pose proof Ix as(((hp&old&fresh&warm&H&AH&Lim&_) &_) &_).
change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(Ydeg s t ev hp len cap(proj1 M)Ev H Lim Floor ltac:(lia)Len Size Grow Fit Run)as(Keys&Bounds&Ptr&Count&Alloc&Words).
set(stop:=Ydeb hp len)in*.
assert(Cells:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i).
{ intros i In;apply Words;[right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys,FLOOKUP_UPDATE|split;[now rewrite Keys,FLOOKUP_UPDATE|split;[exists empty;now rewrite Keys,FLOOKUP_UPDATE|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys,!FLOOKUP_UPDATE;tauto.
- apply(Yden s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop Ix).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
constructor;try assumption.
+unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+unfold stop,Ydeb,Yac;apply aligned_align.
+lia.
+now rewrite Keys,FLOOKUP_UPDATE.
+now rewrite Keys,FLOOKUP_UPDATE.
+intros a Below;apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by lia;lia].
Qed.
End Qal8.
Module Qal9.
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
Import QT QN Que QZ Qap QQ Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM QgM QCd Qby.
Import alignment.
Import QrX QaQ Qat QU4 QSY Qal8 Q7x.
Definition YdfU {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=forall len cap,eval s(YlN 128)=Some(ValWord len) ->Yl s ev 216=Word cap ->len<>n2w 0 ->w2n len<=w2n cap ->YdfQ s ev bs pl rows n bo arr tx log builder msg fence first.
Theorem YdfV {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YdfU s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first/\ (eval s(YlN 128)<>Some(ValWord(n2w 0)) ->YdfQ t ev bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros M Fr I Ready Run;destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ];[split;[exact(YdfI s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Run)|tauto]|].
destruct(Yl s ev 216)as[cap]eqn:Capacity.
pose proof(YWg s ev 216 cap M Fr(proj1(proj1 I))ltac:(cbn;auto)Capacity)as Cap.
pose proof(Ready _ _ Len Capacity NZ)as Reuse.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
- split;[exact(YdfT s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Cap Grow Fit Run)|intro;exact(YdfR s t ev len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1(proj1 I)) (proj2 I)Len Cap Grow Fit Run)].
- specialize(Reuse Within).
destruct(YdfS s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1 I)Reuse Len Capacity NZ Within Fit Run)as(Stack&Own).
split;[split;[exact Stack|destruct Own as(hp&old&fresh&warm&dst&cap' &Layout&_);exact(proj2 Layout)]|auto].
Qed.
End Qal9.
Module QalA.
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
Import QT QN Qap Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM QgM QcL.
Fixpoint returning_suffix(p:prog 64):prog 64:=match p with|Seq a(panLang.Return _ as b)=>Seq a b|Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_suffix q|_=>p end.
Fixpoint returning_prefix(p:prog 64):bool:=match p with|Seq _(panLang.Return _)=>true|Seq a q=>falls_through a&&returning_prefix q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_prefix q|_=>true end.
End QalA.
Module QalB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY.
Import ProtectedGlobal.
Import Parameters.
Import Qal9.
Lemma YdfW {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yl s ev 216=Word(n2w 0) ->YdfU s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Zero len cap _ Cap NZ Le;rewrite Zero in Cap;injection Cap as<-;change(w2n len<=0)in Le;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia. Qed.
End QalB.
Module QSt.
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
Import QT QN QU Qam Que QZ QaK QaA Qap QaG QQ Qbe QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM QpT Qam QgM QCd Qby.
Import alignment.
Import QrX QaQ Qat QSY Qpy Qal9 QalB QJ.
Definition YAa {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=Yl s ev 216=Word(n2w 0) \/YdfQ s ev bs pl rows n bo arr tx log builder msg fence first.
Lemma YdfX {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:YAa s ev bs pl rows n bo arr tx log builder msg fence first ->YdfU s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Z|O];[now apply YdfW|intros len cap N C NZ Fit;exact O]. Qed.
Lemma YdfY {F}(s t:state 64 F)ev rv:YF s ev ->Ya s(strlit "n")(n2w 0) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Yl t ev 216=Word(n2w 0).
Proof.
intros Ev N E.
lazymatch type of E with evaluate(?p,s)=_=>let code:=eval cbn[Yh guestFn_set_retdata body]in p in change(evaluate(code,s)=(Some(panSem.Return rv),t))in E end.
destruct(Y95 s t _ YcNl _ rv eq_refl E)as(w&Test&Path);rewrite(YbIz _ _ _ _ N Test)in Path.
change(evaluate(YcNl,s)=(Some(panSem.Return rv),t))in Path;rewrite clear_return_shape in Path.
destruct(Yc4 _ _ _ _ _ _ Path)as(u&U&R);destruct(Yc4 _ _ _ _ _ _ R)as(v&V&Last).
destruct(Yc4 _ _ _ _ _ _ Last)as(z&Z&End);apply Yqg in End;subst t.
destruct(Ybr _ _ _ _ U)as(_&Gu);destruct(Ybr _ _ _ _ V)as(_&Gv).
assert(Ev':YF v ev)by(unfold YF;rewrite Gv,Gu;exact Ev).
destruct(YbT v z _(panLang.Const(n2w 0))_(n2w 0)(YdQ _ _ ev 216 Ev')eq_refl Z)as(_&Cell&_);exact Cell.
Qed.
Lemma YdfZ {F}(s t:state 64 F)ev:code s=Yi ->YF s ev ->eval s(YlN 128)=Some(ValWord(n2w 0)) ->evaluate(Yqd,s)=(None,t) ->Yl t ev 216=Word(n2w 0).
Proof.
intros C Ev N E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval s)[YlN 120;YlN 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(YlN 120))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(YdfY en z ev rv Ev eq_refl Run)end.
Qed.
Theorem Ydfa {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first/\YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ix V E;destruct(YdfV s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(YdfX _ _ _ _ _ _ _ _ _ _ _ _ _ _ V)E)as(It&Own).
split;[exact It|destruct(classic(eval s(YlN 128)=Some(ValWord(n2w 0))))as[Zero|NZ];[left;exact(YdfZ _ _ ev(proj1 M)(proj1(proj1 Ix))Zero E)|right;exact(Own NZ)]].
Qed.
End QSt.
Module QKP.
Import Base Classical.
Import words.
Import panSem.
Import QaQ Qbv.
Open Scope N_scope.
Definition suspended_output_cells(parent rec:word 64):footprint:=fun a=> (exists i,List.In i[32;216] /\a=(parent+n2w i)%w) \/ (exists i,List.In i[48;72;80] /\a=(rec+n2w i)%w).
Definition suspended_output(parent rec:word 64):heap_assertion.
Proof.
refine {|cells:=suspended_output_cells parent rec;holds:=fun m=>m(parent+n2w 216)%w=Word(n2w 0) /\w2n(load_table m rec 48)<=w2n parent/\ (load_table m rec 80=n2w 0 \/w2n(load_table m rec 72)+w2n(load_table m rec 80)<=w2n(load_table m parent 32))|}.
intros m n Same H.
assert(P:forall i,List.In i[32;216] ->n(parent+n2w i)%w=m(parent+n2w i)%w)by(intros i I;apply Same;left;exists i;auto).
assert(R:forall i,List.In i[48;72;80] ->n(rec+n2w i)%w=m(rec+n2w i)%w)by(intros i I;apply Same;right;exists i;auto).
unfold load_table in*;rewrite !P,!R by(cbn;auto);exact H.
Defined.
End QKP.
Module QBa.
Import Base Classical.
Import words.
Import panSem.
Import QaQ QEJ Qoa QdX Qaa Qap QSt.
Open Scope N_scope.
Import QKP.
Definition suspended_output_cells:=QKP.suspended_output_cells.
Definition suspended_output:=QKP.suspended_output.
Lemma Ydfb {F}(s:state 64 F)parent rec bs pl rows n bo arr tx log builder msg fence first:holds(suspended_output parent rec)(memory s) ->YAa s parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Zero _];left;exact Zero. Qed.
Lemma Ydfc child parent rec:YH parent ->YH child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->forall addr,cells(suspended_output parent rec)addr ->Yfq child rec addr.
Proof.
intros(_&End&_) (_&Endc&_)Gap Above addr[(i&In& ->)|(i&In& ->)].
- change(w2n parent+280<=2965299200)in End;assert(Small:i<280)by(destruct In as[<-|[<-|[]]];lia).
assert(High:w2n child+280<=w2n(parent+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[intros j J;apply YdE0;[exact High|repeat destruct J as[<-|J];try contradiction;lia]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq rec 32)in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(YcNN child rec rec i Gap).
+change(w2n child+280<=2965299200)in Endc;change(dimword 64)with 18446744073709551616;lia.
+now left.
+destruct In as[<-|[<-|[<-|[]]]];lia.
+destruct In as[<-|[<-|[<-|[]]]];lia.
Qed.
Theorem Ydfd {F}(s t:state 64 F)child parent rec:YH parent ->YH child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent -> (forall addr,Yfq child rec addr ->memory t addr=memory s addr) ->holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
intros P C Gap Above Keep;apply holds_local;intros a Own;apply Keep;exact(Ydfc child parent rec P C Gap Above a Own).
Qed.
End QBa.
Module QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbQ QZ Qxf Qc8 Qaj Qhi QZG Qrf QOV Qbr Qc9.
Definition Yv8 {F}(s:state 64 F) (child rec:word 64):=exists base cap top,Yl s child 8=panSem.Word base/\Yl s child 232=panSem.Word cap/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\w2n top<=w2n rec/\ (w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Lemma Ydfe {F}(x y:state 64 F)child rec:Yx y=Yx x ->Yv8 x child rec ->Yv8 y child rec.
Proof. intros Eq(base&cap&top&B&C&T&G);exists base,cap,top;unfold Yl in*;rewrite(f_equal fst Eq:memory y=memory x),(f_equal snd Eq:globals y=globals x);auto. Qed.
Theorem Ydff {F}(s t:state 64 F)parent kind msg fp sp len ret:mapped s ->empty_word s ->YF s parent ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yv8 t child rec.
Proof.
intros M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run.
destruct(YbVf s t parent kind msg fp sp len ret M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run)as(child&rec&base& -> &Active&Rc& (f&top&Fptr&T&Order&Bound) &Below&Bank&End&Ptr&Height&Cap).
exists child,rec;split;[reflexivity|split;[exact Rc|exists base,(n2w 32),top;auto 7]].
Qed.
Lemma Ydfg {F}(s t:state 64 F)ev base sp cap fp top rv:mapped s ->YH ev ->YF s ev ->Yl s ev 8=panSem.Word base ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\Yl t ev 8=panSem.Word base/\Yl t ev 232=panSem.Word cap.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUz _ _ _ s t sp _(Yfl s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUz _ _ _ x u cap _(Yfl x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbV6 YbV7,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(YbVH y sp cap(proj1 K)(proj2 K)Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(YbV5 y v ev base sp cap rv M Fr Ev Base Cap(proj1 K)Gap Room Wid(YbV9 y v sp _(proj1 K)ltac:(lia)Body))as(Gl&New&Capacity&Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yl in*;rewrite Mem,Globals,Gl;auto.
Qed.
End QuV.
Module QNY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qaj Qab QbP.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah QbP QiB Qac Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qah QbP QiB Qac QHK QyN Q0u QZJ Qai QaQ QaM QzZ QS8 QaYl QfF Qap QBz Qgk Qqk Qct Qco QjY Qlr QuV.
Theorem Ydfh input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ya9 s child rec/\Yv8 s child rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycva start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQu op)by(exists fp,sp;auto 7).
destruct(YbQv op z ret(YN _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(Ye8 input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YH7 op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybx op msg 120)Run)as Len.
pose proof(YIz op z _ Mo Arena Run Logic.I)as Az.
destruct(YV4 op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybx op msg 120)Len Run Az)as(ch&rec&Ret' &Ac&C&Low&Gap&Stack&_);rewrite Ret in Ret';injection Ret' as<-.
destruct(Ydff op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybx op msg 120)Len Run)as(c' &r' &Ret2&Cur2&Bank);rewrite Ret in Ret2;injection Ret2 as<-;rewrite C in Cur2;injection Cur2 as<-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|apply(Ydfe z s c rec);[exact(f_equal(@Yx _)End)|exact Bank]].
change(Ya9(Yj s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(empty_word z);unfold empty_word in*;rewrite<-(f_equal(@globals _ _)End:globals s=globals z);exact Es.
Qed.
Theorem Ydfi input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ya9 s child rec.
Proof.
intros D start U P At Time;destruct(Ydfh input ctxt s0 k lower s D U P At Time)as(ev&rec&Fr&Lo&Gap&Stack&Bank);exists ev,rec;auto.
Qed.
End QNY.
Module QalC.
Import QDF Qby QaD QaH QaU Qai Qaa.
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
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QtV Qof QfF Qgk Qbr Qm6 QBU QyW Qch Qln Qba QFz Qij Qa4 Qac QaG.
Import ProtectedGlobal.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QtV Qof QfF Qgk Qbr Qm6 QBU QyW Qch Qln Qba QFz Qij Qa4 Qac QaG Qacz Qaiv.
Import ProtectedGlobal.
Import Qakg Qakj Qakq Qa2 QiH QNY.
Theorem Ydfj input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->exists raised finish,YD1 raised s finish t(ValWord child) /\(if raised then Ybw s child 64<3000 else(forall operand,Ya sys(strlit "target")operand ->Yl s msg 104=Word operand ->Yl finish child 112=Word msg/\Yl finish msg 136=Word(n2w 0) /\(Yl finish msg 168=Word(n2w 1) \/(Yl finish msg 104=Word operand/\memory finish operand=memory s operand))) /\(forall rec,Yre s child rec ->Yre finish child rec) /\exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybw finish child 64+fee=Ybw s child 64/\Yl finish child 192=Yl s child 192).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yd8H s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit)].
{ exists false,s;split;[exact Skip|split].
{ intros operand _ Code;destruct Inputs as(ptr&_&_&_&_&_&Flag&_);exact(conj Link(conj Flag(or_intror(conj Code eq_refl)))). }
split;[auto|];exists 0;split;[now left|split;[lia|reflexivity]]. }
exists raised,finish;split;[exact Exit|].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w).
{ intros f Choice;apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Orders:forall j,List.In j[64;192] ->YgY dispatch(child+n2w j)%w).
{ intros j J;apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
destruct J as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YdeK input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord 168(or_introl eq_refl))Orders Eval)as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(Out:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
destruct raised.
{ change(Ybw dispatch child 64<3000)in Result;unfold Ybw,Yl in*;now rewrite<-In. }
destruct Result as(fee&C&Paid&Spill).
split.
{ intros operand Target Code.
assert(O:YgY dispatch(child+n2w 112)%w).
{ apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Gas:Yl dispatch msg 104=Word operand)by(unfold Yl;rewrite In;exact Code).
destruct(Yd8b input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk&Fg&Addr).
pose proof(Yda5 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval Target Gas)as Val.
destruct InputsE as(ptr&_&_&_&_&_&Fl&_).
unfold Yl in*;rewrite Out;split;[exact Lk|split;[now rewrite Fg|]].
destruct Addr as[Dis|A];[now left|];destruct Val as[Dis|V];[now left|right;rewrite A,Gas,V,In;auto]. }
split.
{ intros rec(Es&Cr&Tag).
assert(Pr:reached QG.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root Prep).
destruct(Ydfi input ctxt s0 k lower s D U' P' Pr ltac:(lia))as(ch&rc&_&Low&Gap&Stack).
destruct Stack as(Ec&Cc&_);unfold YF in*;rewrite Es in Ec;injection Ec as<-;rewrite Cr in Cc;injection Cc as<-.
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;rewrite Yq by(pose proof(w2n_lt child);lia);reflexivity).
assert(O:YgY dispatch y)by(exact(Yde6 start s depth dispatch lower child rec y M0(Yaa _ _ _ D)U' P' Pr ltac:(lia)Layout Visit Eq At Cr ltac:(lia))).
pose proof(YdeB input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))ltac:(lia)O Eval)as Held.
split;[rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun),Gl;exact Es|split].
- rewrite(YbU _ _(@Yoh _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)PrepRun),Gl;exact Cr.
- unfold Yl;change(memory finish y=Word(n2w 0));rewrite Out,Held,In;exact Tag. }
exists fee;split;[exact C|split];unfold Ybw,Yl in*;now rewrite Out,<-In.
Qed.
End QalC.
Module QalD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QZ Qa2 QiH Qgm.
Open Scope N_scope.
Lemma Ydfk {F}(s:state 64 F)child rec:Yre s child rec ->YBo 1 s=Some(Ybw s child 64+Ybw s child 192+1+YgL s child rec).
Proof.
intros(E&C&K);assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
unfold YBo,YcCQ;rewrite E,C;cbn[ValWord];rewrite(YcCS _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];rewrite YcCW;cbn[Yhk List.fold_right];unfold YJa;cbn;now rewrite N.add_0_r.
Qed.
Lemma Ydfl {F}(s t:state 64 F)child rec initial fee:Yre t child rec ->Yl s child 64=panSem.Word(n2w initial) ->initial<dimword 64 ->Yl s child 192=panSem.Word(n2w 0) ->Ybw t child 64+fee=Ybw s child 64 ->Yl t child 192=Yl s child 192 ->exists value,YBo 1 t=Some value/\initial+1<=value+fee<=initial+2.
Proof.
intros Root R Fit S Paid Spill;pose proof(Ydfk t child rec Root)as Pot;rewrite Pot;eexists;split;[reflexivity|].
unfold Ybw in*;rewrite R,w2n_n2w,N.mod_small in Paid by exact Fit;rewrite Spill,S;change(w2n(n2w 0:word 64))with 0.
unfold YgL;destruct(_&&_)%bool;lia.
Qed.
End QalD.
Module QalE.
Import QDF Qby QaH Qaz QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QbO QbX QtT QtV Q7e QfF Qgk Qail Qaip Qaio QiH Qgm QRr QYM QalC Qge Qa2 QalD QFz.
Definition Ydfm {F}(sys last:state 64 F)frame msg:=exists post target,reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post/\evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) /\ Ya sys(strlit "target")target/\w2n target<scratchStart/\w2n msg+176<=scratchStart/\Yl post frame 112=Word msg/\Yl post msg 136=Word(n2w 0) /\ (Yl post msg 168=Word(n2w 1) \/(Yl post msg 104=Word target/\memory post target=memory sys target)).
Theorem Ydfn input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists after last frame msg rec gas,reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yl after frame 112=Word msg/\Yre after frame rec/\YdZr after frame/\Yl after frame 64=Word(n2w 30000000) /\ Yl after frame 192=Word(n2w 0) /\YBo 1 after=Some gas/\30000001<=gas<=30000002/\ exists finish fee value,YD1 false after finish last(ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\Yre finish frame rec/\YBo 1 finish=Some value/\30000001<=value+fee<=30000002/\spendable finish frame+fee=30000000/\(forall post,reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->Yre post frame rec/\spendable post frame+fee=30000000) /\Ydfm sys last frame msg.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdZn input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(en&mid&frame&msg&te&before&returned&out&tx&log&builder&target&Paid&Target&Operand&Code&Low&High&Site&Body&Name&Empty&Order&G& (fence&first&Warm) &Inputs&I&Out&Frame&_).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(YaP _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd7G input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn(reached_trans _ _ _ _ _ _ At Site)Name Empty G Body ltac:(lia))as(after&last&Tail&Exec&Ch&Layout&Packet&Link&Env&Active&h&Prefix&Handle).
assert(Room:w2n msg+176<=w2n h)by(exact(YRW en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
pose proof(YEs en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as Wa.
pose proof(Y4C en after msg bs h h Inputs Prefix Room)as ArgsA.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
assert(PaidA:Yl after msg 40=Word(n2w 30000000)).
{ unfold Yl;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YaP _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(YdZs input ctxt s0 k after frame lower D Un Pn(reached_trans _ _ _ _ _ _ At Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))as(m&rec&g&Fund&Msg&Root&Zero&Left&Spill&Iff&value&Pot&Rate).
rewrite Link in Msg;injection Msg as<-;change(Yl after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as<-.
exists after,last,frame,msg,rec,value;split;[exact Prep|split;[exact Exec|split;[exact Link|split;[exact Root|split;[apply(proj1 Iff);vm_compute;discriminate|]]]]].
split;[exact Left|split;[exact Spill|split;[exact Pot|split;[exact Rate|]]]].
destruct(Ydfj input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut)Layout Link Env ArgsA Wa(proj1 Order)(proj2 Order)(Handle fence first Warm)Exec)as(raised&finish&Exit&Normal).
destruct raised.
{ change(Ybw after frame 64<3000)in Normal;unfold Ybw in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup&Preserved&fee&F&Pay&S).
pose proof(Preserved rec Root)as Rt.
destruct(Ydfl after finish frame rec 30000000 fee Rt Left ltac:(change(30000000<18446744073709551616);lia)Spill Pay S)as(v&Pval&Total).
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold Ybw in*;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
exists finish,fee,v;split;[exact Exit|split;[exact F|split;[exact Rt|split;[exact Pval|split;[exact Total|split;[exact Balance|]]]]]].
destruct Exit as(u&Path&Same&Up).
split.
{ intros post Visit;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(u=post)by(exact(YdZw sys u post(YN _ _(proj1 M)_ _ At) (reached_trans _ _ _ _ _ _ Child Path)Visit));subst u.
split;[exact(YbQK finish post frame rec Same Rt)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst Same:memory post=memory finish);exact Balance. }
destruct(Startup target Target ltac:(unfold Yl;rewrite Keep;[exact Code|rewrite Yq;pose proof(w2n_lt h);lia]))as(Lm&Flg&Miss).
assert(Heap:w2n bs<=w2n h). { pose proof G as(h0&old&fresh&Ptr&_&_&Fit&FitTx&_);unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-;lia. }
exists u,target;split;[exact(reached_trans _ _ _ _ _ _ Child Path)|split;[exact Up|split;[exact Target|split;[pose proof Warm as(hh&_o&_f&_w&Hw&_&Bound&_);unfold Yn in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;change(w2n h<=scratchStart)in Bound;lia|split;[exact(proj1 Empty)|]]]]].
assert(Mu:memory u=memory finish)by exact(f_equal fst Same).
unfold Yl in*;rewrite Mu;split;[exact Lm|split;[exact Flg|]].
destruct Miss as[Dis|(Addr&Word)];[now left|right;split;[exact Addr|rewrite Word,Keep;[exact Operand|lia]]].
Qed.
End QalE.
Module QalF.
Import QaH Qai.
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
Import QZ QhI QaI QbY Qb8 Qd5 QdK Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QacB QdK Qd5 Qb8 QfF Qgk QalE Qaio QiH Qgm QFz Qge.
Theorem Ydfo input ctxt s0 k sys end_ rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->lower<=clock end_ ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first after last frame msg rec gas,reached QG.entry_call start YaM b/\reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\ (first=sys \/Y09 Yk2 b Yof first sys) /\Yj first=Yj b/\(exists fin ret,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin) /\ reached(Yh guestFn_process_unchecked_system_transaction)first preparation after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yl after frame 112=Word msg/\Yre after frame rec/\YdZr after frame/\Yl after frame 64=Word(n2w 30000000) /\ Yl after frame 192=Word(n2w 0) /\YBo 1 after=Some gas/\30000001<=gas<=30000002/\ exists finish fee value,YD1 false after finish last(ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\Yre finish frame rec/\YBo 1 finish=Some value/\30000001<=value+fee<=30000002/\spendable finish frame+fee=30000000/\(forall post,reached(Yh guestFn_process_unchecked_system_transaction)first prepared post ->Yre post frame rec/\spendable post frame+fee=30000000) /\Ydfm first last frame msg.
Proof.
intros D start Root R Cut U P.
pose proof(evaluate_clock _ _ _ _ R)as Time.
destruct(Yd6i input ctxt s0 k sys lower D Root ltac:(lia)U P)as(b&first&bo&arr&pl&rows&n&bs&At&First&Frame&Phase&Journal&Input&KeyLo&Group).
assert(Returned:exists fin ret,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin).
{ destruct Phase as[->|(ret&fin&tail&Run&_&Eq&_&Site)];[exists end_,rv;auto|].
exists fin,ret;split;[exact Run|pose proof(Yas _ _ _ _ Site);lia]. }
destruct Returned as(fin&ret&Run&Past).
pose proof Input as(_&Bs&Lo&Fit&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&_&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
destruct(Ydfn input ctxt s0 k first fin lower bs pl rows n bo arr ret D(reached_trans _ _ _ _ _ _ At First)U P Past Run ltac:(lia)B Group Floor KeyLo)as(after&last&frame&msg&rec&gas&Fields).
exists b,first,after,last,frame,msg,rec,gas;split;[exact At|split;[exact First|split;[exact Phase|split;[exact Frame|split;[exists fin,ret;auto|exact Fields]]]]].
Qed.
End QalF.
Module QalG.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qbr QQ QbQ Qaa Qaj Qab.
Local Opaque evaluate.
Import QvI QaH Qck.
Import SourceSemantics.
Import QvI QiH QfP Qd8 QalD Qib QcA Qck QaM QaB Qap Qaa Qbr Qa2 Qge Qgm.
Theorem Ydfp {F}(post launch en mid head:state 64 F)ev rec ret fee budget:mapped post ->empty_word launch ->mapped launch ->YH ev ->w2n rec+104<=w2n ev ->Yre post ev rec ->spendable post ev+fee=budget ->caller_path(Ylo "frame_start")Ycj launch prepared post ->YkC launch ev ->Yj en=Yj launch ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->Yj head=Yj mid ->Yre head ev rec/\spendable head ev+fee<=budget/\ exists n,YBo 1 head=Some n/\n+fee<=budget+2.
Proof.
intros M Empty Ml Fr Gap Root Balance Path Q Entry Run Finish.
destruct Root as(Ev&Cur&Tag);destruct(YfS _ _ _ _ _ Path)as(z&Prefix&Data).
destruct(YXY _ _ _(proj1 M)Cur Prefix)as(Gl&Keep).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Le:Yx launch=Yx z)by exact(eq_sym Data).
assert(G:globals launch=globals post)by(exact(eq_trans(f_equal snd Le)Gl)).
assert(Mem:forall a,a<>(rec+n2w 24)%w ->memory launch a=memory post a)by(intros a H;rewrite(f_equal fst Le:memory launch=memory z);exact(Keep a H)).
assert(RootL:Yre launch ev rec).
{ unfold Yre;rewrite G;split;[exact Ev|split;[exact Cur|unfold Yl;rewrite Mem;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]]]. }
assert(Cap:spendable launch ev=spendable post ev).
{ unfold spendable,Ybw,Yl;rewrite !Mem;try reflexivity;intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Initial:QvI.root_credit launch ev rec(budget-fee)).
{ destruct RootL as(E&C&T);split;[exact(conj E(conj C(spill_root launch ev rec T)))|lia]. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ml).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Entry;exact Empty).
assert(Geo:Ykn ev rec[])by(split;[exact Fr|split;[exact Gap|intros f H;inversion H]]).
assert(Credit:QvI.root_credit mid ev rec(budget-fee)).
{ refine(Yb6e en mid ev rec ret _ Me Em Geo _ Run).
intros x z0 r Frame Done Body.
apply(YAY launch z0 ev rec _);[|exact Initial].
apply(Yd8x launch x z0 ev r Ml(proj1 RootL)Q(eq_trans Frame Entry));[intros ->;exact Done|exact Body]. }
destruct(YAY mid head ev rec _(f_equal(@Yx F)Finish)Credit)as((Eh&Ch&Chain) &Bound).
inversion Chain;subst;try match goal with H:spill_chain _ _ _[] |- _=>inversion H end.
assert(Single:Yre head ev rec)by(repeat split;assumption).
split;[exact Single|split;[lia|]].
rewrite(Ydfk head ev rec Single);eexists;split;[reflexivity|].
unfold spendable in*;unfold YgL;destruct(_&&_)%bool;lia.
Qed.
Theorem Ydfq {F}(post launch en mid head:state 64 F)ev rec ret fee:mapped post ->empty_word launch ->mapped launch ->YH ev ->w2n rec+104<=w2n ev ->Yre post ev rec ->spendable post ev+fee=30000000 ->caller_path(Ylo "frame_start")Ycj launch prepared post ->YkC launch ev ->Yj en=Yj launch ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->Yj head=Yj mid ->Yre head ev rec/\spendable head ev+fee<=30000000/\ exists n,YBo 1 head=Some n/\n+fee<=30000002.
Proof. exact(Ydfp post launch en mid head ev rec ret fee 30000000). Qed.
End QalG.
Module QalH.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qab.
Local Opaque evaluate.
Import QaH Qck.
Import SourceSemantics.
Import Qd8 Qib QcA Qck QaM QaB Qap Qaa Qa2 Q8s.
Import Parameters.
Lemma Ydfr {F}(post launch:state 64 F)child rec msg target:code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->caller_path(Ylo "frame_start")Ycj launch prepared post ->Yl post child 112=panSem.Word msg ->Yl post msg 136=panSem.Word(n2w 0) -> (Yl post msg 168=panSem.Word(n2w 1) \/Yl post msg 104=panSem.Word target) -> (memory launch target=memory post target ->YUm launch target) ->YkC launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices Test.
destruct(YfS _ _ _ _ _ Path)as(z&Prefix&Data);destruct(YXY _ _ _ C Cur Prefix)as(_&Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->Yl launch msg i=Yl post msg i).
{ intros i I;unfold Yl;apply Heap;rewrite Yq by lia;lia. }
assert(L:Yl launch child 112=panSem.Word msg).
{ unfold Yl;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia]. }
destruct Choices as[Dis|Code].
- destruct(Yl launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End QalH.
Module Q1X.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QHj Qbd QaH QYM.
Lemma Ydfs {F} outside mark p(sys s t:state 64 F):forallb(YaD mark outside)(functions guestAst)=true ->forallb(YaD(fun q=>negb(separated mark outside q))(outside_names YDi))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside q))(outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaR(fun q=>negb(separated mark outside q)) (outside_names YDi)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZc mark outside Closed root sys p s(YUw mark outside Closed root sys p s C Safe A Live)Hit C p t(YUw mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Definition driver_mark(p:prog 64):=match p with Dec k One(panLang.Const _) (Seq(While _(Dec d One _(Seq(If _ _ _)_)))_) =>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")|_=>false end.
Definition outside_driver:=outside_names(map strlit["run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YDi).
Example driver_unique_tables:forallb(YaD driver_mark outside_driver)(functions guestAst)=true/\ forallb(YaD(fun q=>negb(separated driver_mark outside_driver q))(outside_names YDi))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YYb {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_run_frames)s ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_run_frames)t ->s=t.
Proof. destruct driver_unique_tables as(A&B&C);exact(Ydfs outside_driver driver_mark(Yh guestFn_run_frames)sys s t A B C eq_refl). Qed.
End Q1X.
Module QalI.
Import QaG Qd8 QaH QaU Qai Qaa.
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
Import Qak QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qac Qak QhI QaI QaB QcA QbY Qb8 Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QtV Qb8 QfF Qgk QalF QalG QalH Qg4 Qck QcA Qib Qbj QbP Q2o Qge Qgm Qvm QiH Qap.
Theorem Ydft input ctxt s0 k sys end_ rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->lower<=clock end_ ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first head done_ ret frame rec fee n,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\(first=sys \/clock sys<clock first) /\reached(Yh guestFn_process_unchecked_system_transaction)first driver head/\ evaluate(driver,head)=(Some(panSem.Return ret),done_) /\Yre head frame rec/\(fee=0 \/fee=100 \/fee=3000) /\ spendable head frame+fee<=30000000/\YBo 1 head=Some n/\n+fee<=30000002/\YazP head.
Proof.
intros D start Sys Run Cut U P.
destruct(Ydfo input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)as(b&first&after&last&frame&msg&rec&gas&At&First&Phase&Frame& (fin&rv0&Exec&Time) &Prep&Child&_&_&_&_&_&_&_&finish&fee&value&_&Fee&_&_&_&_&Paid&post&target&Post&Up&Target&Ptr&MsgFit&Link&Flag&Choice).
pose proof(reached_trans _ _ _ _ _ _ At First)as System;pose proof(reached_trans _ _ _ _ _ _ System Post)as Rp.
destruct(Paid post Post)as(Root&Balance).
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Up)as(launch&launch_exit&Path&Go&_&End).
pose proof(reached_trans _ _ _ _ _ _ Rp Go)as Ru.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Ru)as Ms.
destruct(YfS _ _ _ _ _ Path)as(z&Prefix&Data).
destruct(YXY _ _ _(proj1 Mp)(proj1(proj2 Root))Prefix)as(G&_).
assert(Gl:globals launch=globals post)by(exact(eq_trans(eq_sym(f_equal snd Data))G)).
assert(Ev:YF launch frame)by(unfold YF;rewrite Gl;exact(proj1 Root)).
assert(Cur:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gl;exact(proj1(proj2 Root))).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args q ls sh Pair R Here Enter T Aren;exact(U p a f args q ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R T;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Post Go))as Tu;rewrite Exec,End in Tu;cbn[snd]in Tu.
destruct(Y0a input ctxt s0 k lower launch frame D U' P' Ru ltac:(pose proof(evaluate_clock _ _ _ _ End);lia)Ev)as(rc&Fr&Cr&Low&Gap).
rewrite Cur in Cr;injection Cr as<-.
assert(Room:w2n frame+280<=dimword 64)by(pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Q:YkC launch frame).
{ destruct Choice as[Disabled|(Address&Kept)].
- destruct(YfS _ _ _ _ _ Path)as(u&Step&EndU);destruct(YXY _ _ _(proj1 Mp)(proj1(proj2 Root))Step)as(_&Keep).
assert(L:forall i,i<=168 ->Yl launch msg i=Yl post msg i).
{ intros i I;unfold Yl;rewrite<- (f_equal fst EndU:memory u=memory launch);apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
assert(Cell:Yl launch frame 112=Word msg).
{ unfold Yl;rewrite<- (f_equal fst EndU:memory u=memory launch),Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia]. }
destruct(Yl launch msg 104)as[w]eqn:A;exists msg,w;split;[exact Cell|split;[rewrite L by lia;exact Flag|split;[exact A|right;right;rewrite L by lia;exact Disabled]]].
- apply(Ydfr post launch frame rec msg target(proj1 Mp)(proj1(proj2 Root))Low Gap Room MsgFit Ptr Path Link Flag(or_intror Address)).
intros Same;apply(YdZe input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia)U P Ycj launch Ru);now rewrite Same,Kept. }
destruct(YaG start_call Yqq launch launch_exit _ eq_refl End)as(next&Call&Tail).
destruct(Ydh launch next None _ _ Call)as(p&ls&sh&startup_ret&mid&Ent&Body&FrameEnd&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock launch))in*.
assert(Ren:reached Ycj launch(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycj launch Yqq next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaG drive(panLang.Return(Var Local(strlit "child")))next launch_exit _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydh next back None _ _ Drive)as(q&ds&rt&out&driver_end&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycj launch driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
pose proof(Ye8 input ctxt s0 k _ _ launch(strlit "evm_empty")D Ru ltac:(cbn;auto))as Empty.
destruct(Ydfq post launch en mid head frame rec _ fee Mp Empty Ms Fr Gap Root Balance Path Q eq_refl Body FrameEnd)as(Rh&Budget&n&Pot&Max).
assert(Order:first=sys \/clock sys<clock first).
{ destruct Phase as[Eq|(r0&f0&t0&Run0&_&T0&_&Later)];[now left|right].
pose proof(Yas _ _ _ _ Later)as C0.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Post Go)Rhead))as C1.
change(evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return r0),f0))in Run0;rewrite Run0,Dr in C1;cbn[snd]in C1.
pose proof(evaluate_clock _ _ _ _ Dr)as C2.
pose proof(Yas _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Post Go)Step))as C3.
destruct Enter as(_&_&_&Nz);assert(Ch:clock head=clock next-1)by reflexivity;lia. }
exists b,first,head,driver_end,out,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Post Go)Rhead)|split;[exact Dr|split;[exact Rh|split;[exact Fee|split;[exact Budget|split;[exact Pot|split;[exact Max|]]]]]]]]]].
destruct Rh as(Eh&Ch&Kind);exists frame,rec;split;[exact Eh|split;[exact Ch|split;[exact Kind|unfold spendable in Budget;lia]]].
Qed.
Import Q1X.
Theorem Ydfu input ctxt s0 k sys end_ rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->lower<=clock end_ ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first frame rec fee n,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\ (first=sys \/clock sys<clock first) /\ (fee=0 \/fee=100 \/fee=3000) /\ (exists head,reached(Yh guestFn_process_unchecked_system_transaction)first driver head) /\ forall h,reached(Yh guestFn_process_unchecked_system_transaction)first driver h ->Yre h frame rec/\ spendable h frame+fee<=30000000/\YBo 1 h=Some n/\n+fee<=30000002/\YazP h.
Proof.
intros D start Sys Run Cut U P.
destruct(Ydft input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)as(b&first&head&done_&ret&frame&rec&fee&n&At&First&Order&Head&Dr&Root&Fee&Paid&Pot&Max&Fund).
exists b,first,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact Fee|split;[now exists head|]]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At First))as Mf.
intros h H;rewrite(YYb first h head(proj1 Mf)H Head);exact(conj Root(conj Paid(conj Pot(conj Max Fund)))).
Qed.
End QalI.
Module QWR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Open Scope N_scope.
Import QaN5 QT Qa3.
Import QJ QaH.
Definition Ydfv {F}(start:state 64 F)lower(h:state 64 F):=exists sys last ret,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ (forall other,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)other ->clock other<=clock sys) /\ evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),last) /\lower<=clock last/\ reached(Yh guestFn_process_unchecked_system_transaction)sys driver h.
End QWR.
Module Qd9.
Import Base.
Import string.
Import mlstring.
Import Qbx Qmd QmS Qj0 Qxg Qq4 QjL Qhn Qid Qh8 Qie Qxw Q6O.
Open Scope N_scope.
Definition Ydfw credit:=9+(4+Ybrk)*credit.
Definition Ydfx message transaction:=Yant(YcBO YcDV YcAy transaction(YasQ message YbrO YbtZ YcDY)).
Definition Ydfy credit:=match YaI(YbrW(Ydfw credit))(strlit "process_message_call")with|None=>None|Some message=>match Ybsn message YbrO with|None=>None|Some transaction=>Some(Ydfx message transaction)end end.
Definition Ydfz credit:=option_map(YcAb YcDV YcAy) (Ydfy credit).
  Definition YFk:N:=N.max 16777216 30000000+2.
End Qd9.
Module QalJ.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Qvq QcI Qeu QG QJ QN QT QQ QaY QaA Qad Qdi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydg0 {F}(s t:state 64 F)de se ne dst n:mapped s ->eval s de=Some(ValWord dst) ->eval s ne=Some(ValWord n) ->w2n dst+w2n n<=w2n Yy ->evaluate(discard "memcpy"[de;se;ne],s)=(None,t) ->globals t=globals s/\ forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros Map Destination Length Room Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(args&body&ls&sh&ret&last&Args&Lookup&Copy&_& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Enter:entry_call s(strlit "memcpy")[de;se;ne]body ls sh).
{ exists args;split;[exact Args|split;[exact Lookup|]].
exact(YkD _ _ _ _ Run). }
pose proof Lookup as CodeLookup;rewrite(proj1 Map)in CodeLookup.
assert(Frame:globals last=globals s).
{ exact(YC2(strlit "memcpy")eq_refl args body ls sh CodeLookup en last _(proj1 Map)Copy). }
split;[exact Frame|].
intros a Older.
assert(Avoid:YdN8 s[de;se;ne]a).
{ intros d source len A;cbn[OPT_MMAP]in A;rewrite Destination,Length in A.
destruct(eval s se)as[v|]in A;[injection A as<- _<-|discriminate A].
assert(w2n Yy+32<dimword 64)by(vm_compute;reflexivity).
split;[lia|split;[lia|now left]]. }
pose proof(YdN9 s _ body ls sh a(proj1 Map)Enter Avoid)as SeparatedRanges.
assert(Check:table_routine 1(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(YaxJ body en a 1(proj1 Map)SeparatedRanges _ _ _ _ _ Check CodeLookup en last _(reached_root _ _)Copy).
Qed.
End QalJ.
Module QalK.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QalJ Qbt QaB Qab QaM QJ QN QT QQ QaY Qae Qad Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Ast.
Import QaBc.
Definition copied_words {F}(s t:state 64 F)(src dst:word 64)count:Prop:=forall i,i<count ->memory t(dst+n2w(8*i))%w=memory s(src+n2w(8*i))%w.
Theorem Ydg1 {F}(s t:state 64 F)key de se tail hp src count ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->aligned 3 hp ->aligned 3 src ->w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->eval s de=Some(ValWord(n2w(8*count))) -> (forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) -> (forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->eval(set_var key(ValWord hp)(set_locals(locals s)z))se=Some(ValWord src)) ->evaluate(DecCall key One(strlit "alloc")[de](Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->let next:=Yac hp(n2w(8*count))in exists u last,mapped u/\Yn u next/\w2n hp+8*count<=w2n next<=w2n Yy/\ globals u=(globals s|+ (strlit "heap_ptr",ValWord next)) /\locals u=(locals s|+ (key,ValWord hp)) /\ (forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u src hp count/\ evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros Map Heap Limit Al As Before Cap Len Size Source Run next.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&sh&value&allocated&done_&Args&Lookup&Alloc&After& ->).
rewrite(proj1 Map)in Lookup.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lookup)as(n& -> &Nloc& ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as<-;exact E. }
destruct(Yd8(set_locals ls(dec_clock s))allocated n value(proj1 Map)Nloc Alloc)as(p&Old&Space&Top& -> &Memory&Globals).
change(Yn s p)in Old;unfold Yn in Old,Heap;rewrite Heap in Old;injection Old as<-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in*.
destruct(YaG(discard "memcpy"[Var Local key;se;de])tail before done_ ret eq_refl After)as(u&Copy&TailRun).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(Ydg0 before u _ _ _ hp n Mb Destination Length ltac:(lia)Copy)as(Frame&Writes).
assert(Gu:globals u=(globals s|+ (strlit "heap_ptr",ValWord(Yac hp n))))by exact(eq_trans Frame Globals).
rewrite Len in Nval;injection Nval as<-.
assert(Sz:w2n(@n2w 64(8*count))=8*count)by(rewrite w2n_n2w;apply N.mod_small;lia). change(w2n hp+w2n(@n2w 64(8*count))<=w2n next)in Space;rewrite Sz in Space.
change(w2n next<=w2n Yy)in Top.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Domain&_&Endian&_).
assert(Src:eval before se=Some(ValWord src))by(exact(Source allocated Memory Domain Endian)).
pose proof(Ybaw before u(Var Local key)se de src hp count(proj1 Mb)Destination Src Length Cap As Al Before ltac:(pose proof(w2n_lt next);lia)Copy)as Image.
exists u,done_;split;[exact(YI _ _ _ _ Copy Mb)|split].
- unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[exact Gu|split;[rewrite(Yil _ _ _ _ Copy);reflexivity|split]]].
+intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
+split;[|exact(conj TailRun eq_refl)].
intros i I;specialize(Image(n2w i));rewrite w2n_n2w,N.mod_small in Image by lia;specialize(Image I).
rewrite !Ybau,!w2n_n2w,!N.mod_small in Image by lia.
rewrite Image;exact(f_equal(fun m=>m(src+n2w(8*i))%w)Memory).
Qed.
End QalK.
Module QCK.
Import Base.
Import words.
Import panSem.
Import Qat Qae Qs2 Qau Qa9 QaQ QaJ Qaa Qad.
Import Ast.
Import mlstring.
Import string.
Import QT Qae QaJ QU QQ.
Open Scope N_scope.
Definition Ydg2(hp:word 64)r(word_address:word 64):=let a:=table_arrays_at r in exists base bytes,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp/\ YoY base bytes(Yo r)(array_keys a)(array_nodes a)(array_order a) (Yde a)(Qat.table_stride r) /\YD base bytes word_address.
Lemma YJv {F}(en z:state 64 F)hp r key value ret w:Ybl en hp r ->Yn en hp ->w2n hp<=w2n Yy ->mapped en ->Ya en(strlit "t")(Yo r) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->Ydg2 hp r w ->memory z w=memory en w.
Proof.
intros Ready H Limit E T K V Run(base&bytes&Low&Size&Top&Apart&Own).
exact(Ylk en z hp r key value ret Ready H Limit E T K V Run base bytes w Low Size Top Apart Own).
Qed.
Lemma Ydg3 hp r owns base bytes off:Yau owns r ->owns base bytes ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(hp:word 64) ->off+8<=bytes ->Ydg2 hp r(base+n2w off)%w.
Proof.
intros Apart O Low Size Top Slot;exists base,bytes;split;[exact Low|split;[exact Size|split;[exact Top|split]]].
- exact(proj1(YfV owns r)Apart _ _ O).
- pose proof(w2n_lt hp);unfold YD;rewrite Yq by lia;lia.
Qed.
End QCK.
Module QalL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab QuP QcU Qpl QCK Qau Qa9 QaJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ydg4 {F}(s:state 64 F)hp next row:YaT s hp row ->w2n hp<=w2n next ->YaT s next row.
Proof.
intros((B&Width&Wide&Contents) &Links)Grow;split;[split;[exact B|split;[exact Width|split;[exact Wide|]]]|exact Links].
exact(Ymt s s hp next _ _ _(table_lanes row)_ Contents Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma Ydg5 {F}(t:state 64 F)hp stop row nodes ord w:Ybl t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->Ydg2 hp row w ->Ydg2 stop(relocated_row row hp nodes ord)w.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots& ((_&NR&_) &_&KN&_) &_)Grow(base&bytes&Low&Sz&Top& (Header&_) &Own).
exists base,bytes;split;[exact Low|split;[exact Sz|split;[lia|split;[|exact Own]]]].
unfold YoY;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold YU;repeat split;left;lia.
Qed.
End QalL.
Module QalM.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalK QaL Qt2 QU QQ Qad QN QT Qa1 Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ydg6:=match Yh guestFn_htab_copy with|Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ q)))=>q|_=>Skip end.
Theorem Ydg7 {F}(s t:state 64 F)tab hp cap stride ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->aligned 3 hp ->aligned 3 tab ->w2n tab+88<=w2n hp ->Ya s(strlit "t")tab ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->let next:=Yac hp(n2w 88)in exists u last,mapped u/\Yn u next/\w2n hp+88<=w2n next<=w2n Yy/\ Ya u(strlit "t")tab/\Ya u(strlit "n")hp/\ Ya u(strlit "nodecap")(n2w cap) /\Ya u(strlit "stride")(n2w stride) /\ (forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u tab hp 11/\ evaluate(Ydg6,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M H Lim Al At Older T[Dc C] [Ds S]Run next.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&Rest& ->).
change(eval s(Qjj.Ye9 80)=Some v)in Read.
rewrite(YdB s tab 80 _ T Dc C)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&prior&Read&Body& ->).
set(pre:=set_var(strlit "nodecap")(ValWord(n2w cap))s)in*.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
change(eval pre(Qjj.Ye9 8)=Some v)in Read.
rewrite(YdB pre tab 8 _ Tp Ds S)in Read;injection Read as<-.
set(en:=set_var(strlit "stride")(ValWord(n2w stride))pre)in*.
assert(Te:Ya en(strlit "t")tab)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tp).
destruct(Ydg1 en prior(strlit "n")(Const(n2w 88))(Var Local(strlit "t"))Ydg6 hp tab 11 ret M H Lim Al At Older ltac:(vm_compute;reflexivity)eq_refl ltac:(intros;reflexivity)ltac:(intros;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te)Body)as(u&last&Mu&Hu&Fit&Gu&Lu&Old&Image&Tail&End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[exact Fit|]]].
assert(Local:Ya u(strlit "t")tab/\Ya u(strlit "n")hp/\ Ya u(strlit "nodecap")(n2w cap) /\Ya u(strlit "stride")(n2w stride)).
{ unfold Ya;rewrite Lu;unfold en,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Tu&Nu&Cu&Su);exact(conj Tu(conj Nu(conj Cu(conj Su(conj Old(conj Image(conj Tail End))))))).
Qed.
End QalM.
Module QalN.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalK QaL Qt2 QU QQ Qad QN QT Qae QaB Qab QaY Qjj QaK QaO Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ydg8 key off size tail:prog 64:=DecCall key One(strlit "alloc")[size] (Seq(discard "memcpy"[Var Local key;Ye9 off;size]) (Seq(Store(increment(strlit "n")(n2w off))(Var Local key))tail)).
Theorem Ydg9 {F}(s t:state 64 F)key off size tail hp tab hdr src count ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->aligned 3 hp ->aligned 3 src ->w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->w2n hdr+off+8<=w2n hp ->key<>strlit "t" ->key<>strlit "n" ->Ya s(strlit "t")tab ->Ya s(strlit "n")hdr ->Yan s tab off src ->eval s size=Some(ValWord(n2w(8*count))) -> (forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))size=eval s size) ->evaluate(Ydg8 key off size tail,s)=(Some(panSem.Return ret),t) ->let next:=Yac hp(n2w(8*count))in exists u last,mapped u/\Yn u next/\w2n hp+8*count<=w2n next<=w2n Yy/\ locals u=(locals s|+ (key,ValWord hp)) /\memaddrs u=memaddrs s/\ Yan u hdr off hp/\ (forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a) /\ copied_words s u src hp count/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M H L Al As Older Size Fit K J T N[Dom Cell]Len Same Run next.
assert(Read:forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->eval(set_var key(ValWord hp)(set_locals(locals s)z))(Ye9 off)=Some(ValWord src)).
{ intros z Mem D B;apply(YdB _ tab).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption.
- change(memaddrs z(tab+n2w off)%w);rewrite D;exact Dom.
- change(memory z(tab+n2w off)%w=Word src);rewrite Mem;exact Cell. }
destruct(Ydg1 s t key size(Ye9 off)_ hp src count ret M H L Al As Older Size Len Same Read Run)as(x&last&Mx&Hx&Ext&Gx&Lx&Old&Image&Body&End).
destruct(YaG(Store(increment(strlit "n")(n2w off))(Var Local key))tail x last ret eq_refl Body)as(u&StoreRun&Rest).
assert(Nx:Ya x(strlit "n")hdr).
{ unfold Ya;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
assert(Kx:Ya x key hp).
{ unfold Ya;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
destruct(YbT x u _(Var Local key)_ hp(Ybj _ _ _ _ Nx)Kx StoreRun)as(D&W&Frame).
destruct(Ybr _ _ _ _ StoreRun)as(Lu&Gu).
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
pose proof(proj1(evaluate_invariants _ _ _ _ Rest))as De.
change(memaddrs(Yj t)=memaddrs s)in Dt;rewrite End in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
exists u,last;split;[exact(YI _ _ _ _ StoreRun Mx)|split;[unfold Yn;rewrite Gu;exact Hx|]].
split;[exact Ext|split;[congruence|split;[exact Du|split]]].
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ StoreRun));exact D|exact W].
- split;[intros;rewrite Frame by assumption;auto|split;[|exact(conj Rest End)]].
intros i I;rewrite Frame;[apply Image;exact I|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt next);fold next in Ext;lia);lia].
Qed.
End QalN.
Module QalO.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalK QaL QU QQ Qad QN QT Qae Qab.
Import extra.
Import QalM QalN QpR Qd1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Inductive component:=key_array|node_array|order_array.
Definition YdgA c:=strlit(match c with key_array=>"keys"|node_array=>"nodes"|order_array=>"order" end).
Definition YdgB c:N:=match c with key_array=>32|node_array=>40|order_array=>48 end.
Definition YdgC lanes c:N:=match c with key_array=>lanes|node_array=>4|order_array=>1 end.
Definition YdgD c:exp 64:=match c with key_array=>Var Local(strlit "stride")|node_array=>Const(n2w 32)|order_array=>Const(n2w 8)end.
Definition YdgE cap lanes c:=(cap+1)*YdgC lanes c.
Fixpoint copy_schedule cs:prog 64:=match cs with[]=>panLang.Return(Var Local(strlit "n")) |c::rest=>Ydg8(YdgA c)(YdgB c)(YaaM(strlit "nodecap")(YdgD c))(copy_schedule rest)end.
Lemma YdgF:Ydg6=copy_schedule[key_array;node_array;order_array].
Proof. reflexivity. Qed.
Definition copy_bindings {F}(s:state 64 F)tab hdr cap lanes:=Ya s(strlit "t")tab/\Ya s(strlit "n")hdr/\Ya s(strlit "nodecap")(n2w cap) /\Ya s(strlit "stride")(n2w(8*lanes)).
Definition YdgG {F}(s:state 64 F)(tab hp:word 64)cap lanes c src:=Yan s tab(YdgB c)src/\aligned 3 src/\w2n src+8*YdgE cap lanes c<=w2n hp.
Definition YdgH {F}(s u:state 64 F)hdr hp cap lanes c src:=let off:=YdgB c in let count:=YdgE cap lanes c in Yan u hdr off hp/\copied_words s u src hp count/\ (forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a).
Theorem YdgI {F}(s t:state 64 F)tab hdr hp cap lanes c cs src ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n hdr+88<=w2n hp ->copy_bindings s tab hdr cap lanes ->YdgG s tab hp cap lanes c src ->evaluate(copy_schedule(c::cs),s)=(Some(panSem.Return ret),t) ->let count:=YdgE cap lanes c in let next:=Yac hp(n2w(8*count))in exists u last,mapped u/\Yn u next/\aligned 3 next/\w2n hp+8*count<=w2n next<=w2n Yy/\ copy_bindings u tab hdr cap lanes/\memaddrs u=memaddrs s/\YdgH s u hdr hp cap lanes c src/\ evaluate(copy_schedule cs,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M H Al L Floor(T&Nn&C&S) (Slot&Asrc&Ext)Run count next.
assert(W:eval s(YdgD c)=Some(ValWord(n2w(8*YdgC lanes c))))by(destruct c;[exact S|reflexivity|reflexivity]).
pose proof(Yabv s _ _ _ _ C W)as Length.
replace((cap+1)*(8*YdgC lanes c))with(8*count)in Length by(unfold count,YdgE;nia).
assert(Max:8*count+32<dimword 64).
{ change(w2n Yy)with 2952790016 in L;change(dimword 64)with 18446744073709551616;fold count in Ext;lia. }
destruct(Ydg9 s t(YdgA c)(YdgB c)_(copy_schedule cs)hp tab hdr src count ret M H L Al Asrc Ext Max ltac:(destruct c;cbn[YdgB];lia)ltac:(destruct c;discriminate)ltac:(destruct c;discriminate)T Nn Slot Length ltac:(intros;destruct c;cbn[YaaM YdgA YdgD eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity)Run)as(u&last&Mu&Hu&Fit&Lu&D&Slot' &Keep&Image&Tail&End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[apply aligned_align|split;[exact Fit|]]]].
assert(B:copy_bindings u tab hdr cap lanes).
{ unfold copy_bindings,Ya;rewrite Lu;destruct c;cbn[YdgA];rewrite !FLOOKUP_UPDATE;auto. }
exact(conj B(conj D(conj(conj Slot'(conj Image Keep))(conj Tail End)))).
Qed.
End QalO.
Module QalP.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalK QaL QQ Qad QN QT Qae Qab QalO Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint array_images {F}(s t:state 64 F)hdr hp cap lanes src cs:Prop:=match cs with[]=>Yn t hp|c::rest=>let count:=YdgE cap lanes c in let next:=Yac hp(n2w(8*count))in w2n hp+8*count<=w2n next<=w2n Yy/\Yan t hdr(YdgB c)hp/\ copied_words s t(src c)hp count/\array_images s t hdr next cap lanes src rest end.
Definition YdgJ hdr cs a:=forall c,List.In c cs ->a<>(hdr+n2w(YdgB c):word 64)%w.
Lemma YdgK c:YdgB c+8<=88.
Proof. destruct c;vm_compute;discriminate||reflexivity. Qed.
Lemma YdgL c d:YdgB c=YdgB d ->c=d.
Proof. destruct c,d;congruence||discriminate. Qed.
Lemma YdgM {F}(s u last t:state 64 F)hdr hp cap lanes src cs:Yj t=Yj last -> (forall c,List.In c cs ->copied_words s u(src c)(src c)(YdgE cap lanes c)) ->array_images u last hdr hp cap lanes src cs ->array_images s t hdr hp cap lanes src cs.
Proof.
intros Frame;revert hp;induction cs as[|c cs IH];intros hp Src Images;cbn in Images|-*.
- unfold Yn;change(FLOOKUP(globals(Yj t))(strlit "heap_ptr")=Some(ValWord hp));rewrite Frame;exact Images.
- destruct Images as(Fit&Slot&Image&Tail);split;[exact Fit|split].
+change(Yan(Yj t)hdr(YdgB c)hp);rewrite Frame;exact Slot.
+split;[intros i I;rewrite(f_equal(fun z=>memory z(hp+n2w(8*i))%w)Frame:memory t(hp+n2w(8*i))%w=memory last(hp+n2w(8*i))%w),Image by exact I;apply(Src c(or_introl eq_refl));exact I|].
apply IH;[intros d D;apply Src;right;exact D|exact Tail].
Qed.
Theorem YdgN {F}(s t:state 64 F)tab hdr hp cap lanes src cs ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n hdr+88<=w2n hp ->w2n tab+88<=w2n hdr ->copy_bindings s tab hdr cap lanes ->List.NoDup cs -> (forall c,List.In c cs ->YdgG s tab hdr cap lanes c(src c)) ->evaluate(copy_schedule cs,s)=(Some(panSem.Return ret),t) ->ret=ValWord hdr/\array_images s t hdr hp cap lanes src cs/\ forall a,w2n a+8<=w2n hp ->YdgJ hdr cs a ->memory t a=memory s a.
Proof.
revert s t hp;induction cs as[|c cs IH];intros s t hp M H Al L Floor Tab B Dist Sources Run.
- destruct B as(_&Nn&_);cbn[copy_schedule]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Nn in Run.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as<- <-;split;[reflexivity|split;[exact H|reflexivity]].
- inversion Dist as[|? ? Fresh NoDup];subst.
pose proof(Sources c(or_introl eq_refl))as(Slot&Asrc&Ext).
destruct(YdgI s t tab hdr hp cap lanes c cs(src c)ret M H Al L Floor B(conj Slot(conj Asrc(N.le_trans _(w2n hdr) (w2n hp)Ext ltac:(lia))))Run)as(u&last&Mu&Hu&Au&Fit&Bu&Du& (New&Image&Keep) &Tail&Frame).
set(count:=YdgE cap lanes c)in*;set(next:=Yac hp(n2w(8*count)))in*.
assert(Small:=YdgK c).
assert(Below:forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
{ intros a A;apply Keep;[lia|intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt hp);lia);lia]. }
assert(Src:forall d,List.In d cs ->YdgG u tab hdr cap lanes d(src d)).
{ intros d D;destruct(Sources d(or_intror D))as([Dom Cell] &Align&Bound).
split;[split;[rewrite Du;exact Dom|unfold Yl;rewrite Below;[exact Cell|pose proof(YdgK d);rewrite Yq by(pose proof(w2n_lt hdr);lia);lia]]|auto]. }
destruct(IH u last next Mu Hu Au(proj2 Fit)ltac:(lia)Tab Bu NoDup Src Tail)as(R&Images&Old).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(Yj t)a=memory(Yj last)a);now rewrite Frame. }
split;[exact R|split].
+cbn[array_images];fold count next;split;[exact Fit|split].
*destruct New as(D&Written);split.
-- rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-Du;exact D.
-- unfold Yl;rewrite Final,Old;[exact Written|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(YdgK d).
rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia).
apply Fresh;replace c with d by(apply YdgL;lia);exact In.
*split.
-- intros i I;rewrite Final,Old;[apply Image;exact I|rewrite Yq by(pose proof(w2n_lt next);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(YdgK d).
rewrite !Yq in Eq by(pose proof(w2n_lt next);lia);lia.
-- eapply YdgM;[exact Frame| |exact Images].
intros d In i I;apply Below;destruct(Sources d(or_intror In))as(_&_&Bound).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
+intros a A Apart;rewrite Final,Old;[apply Keep;[exact A|apply Apart;left;reflexivity]|lia|].
intros d In;apply Apart;right;exact In.
Qed.
End QalP.
Module QalQ.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab QalM QalO QalP Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdgO:=[key_array;node_array;order_array].
Theorem YdgP {F}(s t:state 64 F)tab hp cap lanes src ret:mapped s ->Yn s hp ->aligned 3 hp ->aligned 3 tab ->w2n hp<=w2n Yy ->w2n tab+88<=w2n hp ->Ya s(strlit "t")tab ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w(8*lanes)) -> (forall c,YdgG s tab hp cap lanes c(src c)) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\array_images s t hp(Yac hp(n2w 88))cap lanes src YdgO/\ (forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(tab+n2w(8*i))%w) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Al At L Tab T Cap Str Src Run.
destruct(Ydg7 s t tab hp cap(8*lanes)ret M H L Al At Tab T Cap Str Run)as(u&last&Mu&Hu&Fit&Tu&Nu&Cu&Su&Old&Image&Tail&Frame).
set(next:=Yac hp(n2w 88))in*.
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dl.
change(memaddrs(Yj t)=memaddrs s)in Dt;rewrite Frame in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
assert(Sources:forall c,List.In c YdgO ->YdgG u tab hp cap lanes c(src c)).
{ intros c _;destruct(Src c)as([D Cell] &Align&Ext);split;[split;[rewrite Du;exact D|unfold Yl;rewrite Old;[exact Cell|pose proof(YdgK c);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|auto]. }
rewrite YdgF in Tail.
assert(Dist:List.NoDup YdgO)by(repeat constructor;cbn;intuition discriminate).
destruct(YdgN u last tab hp next cap lanes src YdgO ret Mu Hu ltac:(apply aligned_align) (proj2 Fit)(proj1 Fit)Tab(conj Tu(conj Nu(conj Cu Su)))Dist Sources Tail)as(R&Arrays&Same).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(Yj t)a=memory(Yj last)a);now rewrite Frame. }
split;[exact R|split].
- eapply YdgM;[exact Frame| |exact Arrays].
intros c In i I;apply Old;destruct(Src c)as(_&_&Ext);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+intros i I I4 I5 I6;rewrite Final,Same;[apply Image;exact I|rewrite Yq by(pose proof(w2n_lt next);lia);lia|].
intros c In Eq;apply(f_equal w2n)in Eq;pose proof(YdgK c);rewrite !Yq in Eq by(pose proof(w2n_lt next);lia).
destruct c;cbn[YdgB]in Eq;lia.
+intros a A;rewrite Final,Same;[apply Old;exact A|lia|];intros c In Eq;subst a;pose proof(YdgK c);rewrite Yq in A by(pose proof(w2n_lt next);lia);lia.
Qed.
End QalQ.
Module QalR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab QalQ QalP QalO Qa9 QaJ Qat QdQ QaBD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdgQ row c:=let a:=table_arrays_at row in match c with|key_array=>array_keys a|node_array=>array_nodes a|order_array=>array_order a end.
Theorem YdgR {F}(s:state 64 F)hp row:mapped s ->Ybl s hp row ->let tab:=Yo row in let lanes:=table_lanes row in let cap:=Yde(table_arrays_at row)in aligned 3 tab/\w2n tab+88<=w2n hp/\Yan s tab 80(n2w cap) /\Yan s tab 8(n2w(8*lanes)) /\ forall c,YdgG s tab hp cap lanes c(YdgQ row c).
Proof.
intros M(_&Width&Wide&Half&Ak&An&Ao&End&pos&next&live&slots&Layout&Header&_)tab lanes cap.
fold cap in End,Layout,Header;unfold YdN in Layout.
destruct Layout as((Tn&No&Eo) &Tk&Kn&Pos&Sz& [D _] &S&K&Nn&P&O).
assert(At:aligned 3 tab).
{ apply YbZP;rewrite<-(proj2 M);change(memaddrs s(tab+n2w 0)%w)in D;rewrite(proj1 WORD_ADD_0)in D;exact D. }
split;[exact At|split;[unfold tab;lia|split;[apply Header;right;right;left;reflexivity|split;[exact S|]]]].
intros c;destruct c;unfold YdgG;cbn[YdgQ YdgB YdgE YdgC];split;[exact K|split;[exact Ak|]|exact Nn|split;[exact An|]|exact O|split;[exact Ao|]];unfold table_stride in Kn;unfold lanes,YdgE;cbn[YdgC];nia.
Qed.
Theorem YdgS {F}(s t:state 64 F)hp row ret:mapped s ->Ybl s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "t")(Yo row) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->let cap:=Yde(table_arrays_at row)in let lanes:=table_lanes row in ret=ValWord hp/\array_images s t hp(Yac hp(n2w 88))cap lanes(YdgQ row)YdgO/\ (forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(Yo row+n2w(8*i))%w) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ready H Al L T Run cap lanes.
destruct(YdgR s hp row M Ready)as(At&Low&Cap&Str&Src).
exact(YdgP s t(Yo row)hp cap lanes(YdgQ row)ret M H Al At L Low T Cap Str Src Run).
Qed.
End QalR.
Module QalS.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalK QQ QT Qab.
Import SourceSemantics Parameters.
Import QnD QaBV QaBc QaDl Q7T QaBv QHE Qaa Qe6 Qfg QnW QaBu.
Open Scope N_scope.
Lemma YdgT {F}(s t:state 64 F)old new cap:copied_words s t old new(cap+1) ->forall i,w2n i<=cap ->memory t(Yf8 new i)=memory s(Yf8 old i).
Proof. intros Copy i Ix;rewrite !Ybau;apply Copy;lia. Qed.
Lemma YdgU {F}(s t:state 64 F)old new cap:mapped t ->sourceBase<=w2n new ->w2n new+(cap+1)*32<=scratchStart ->aligned 3 new ->copied_words s t old new((cap+1)*4) ->forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->memory t(Yb6 new i(n2w off))=memory s(Yb6 old i(n2w off)) /\memaddrs t(Yb6 new i(n2w off)).
Proof.
intros M B E Al Copy i off Ix In;assert(Lane:exists j,off=8*j/\j<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(j& -> &J);rewrite !YbaZ;split;[apply Copy;lia|].
rewrite(proj2 M);apply Y7L;assert(Small:scratchStart<dimword 64)by reflexivity;try(rewrite Yq by lia;lia);apply Ybba;[exact Al|lia|lia].
Qed.
Theorem YdgV {F}(s t:state 64 F)old new cap lanes size:mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 new ->sourceBase<=w2n old ->w2n old+(cap+1)*(8*lanes)<=scratchStart ->sourceBase<=w2n new ->w2n new+(cap+1)*(8*lanes)<=scratchStart ->size<=8*lanes ->copied_words s t old new((cap+1)*lanes) ->forall i q,w2n i<=cap ->w2n q<size*8 ->Ydj t(slot_address new i(8*lanes))q=Ydj s(slot_address old i(8*lanes))q.
Proof.
intros M Mt End Ao An Bo Eo Bn En Width Copy i q Ix Cut.
assert(Cells:forall idx,w2n idx<(cap+1)*lanes ->memory t(Yf8 new idx)=memory s(Yf8 old idx)).
{ intros;rewrite !Ybau;apply Copy;assumption. }
pose proof(YbkJ s t old new((cap+1)*lanes)M Mt End Ao An Bo ltac:(nia)Bn ltac:(nia)Cells)as Bytes.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
pose proof(N.mul_le_mono_r _ _(8*lanes)Ix)as Off.
unfold Ydj;fold j;unfold slot_address.
change(byte_offset new(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset new(w2n i*(8*lanes)))j).
change(byte_offset old(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset old(w2n i*(8*lanes)))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End QalS.
Module QalT.
Import Base Classical.
Import words.
Import panSem.
Import Qaa1 Qiy QaZm QaK1 QRh Qfg.
Open Scope N_scope.
Theorem copied_journal_parents {F} (s:state 64 F) (m:YFK)nodes moved root bits live tag:journal_parent_links(memory s)nodes root bits live tag ->YpQ s nodes bits live tag ->live root -> (forall i off,live i ->List.In off[0;8;16;24] ->m(Yb6 moved i(n2w off))=memory s(Yb6 nodes i(n2w off))) ->journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->List.In off[0;8;16;24] ->YgE m moved i off=YgE(memory s)nodes i off).
{ intros i off L Fit;unfold YgE;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(cbn;auto));exact Top.
- intros i off L Int Lane;assert(Fit:List.In off[0;8;16;24])by(destruct Lane;subst;cbn;auto).
rewrite(Field i off L Fit).
destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(YgE(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y6k _ _ _ _ _ A);exact LL|rewrite(Y6k _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(cbn;auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(cbn;auto)),(Field i 16 L ltac:(cbn;auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(cbn;auto)).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P ltac:(cbn;auto)),(Field _ 16 P ltac:(cbn;auto));auto.
Qed.
Import Qe6 QaZx.
Lemma YdgW {F}(s t:state 64 F)nodes moved order fresh pos bits live tag:Yd0L(memory s)nodes order pos live tag bits -> (forall j,w2n j<w2n pos ->memory t(Yf8 fresh j)=memory s(Yf8 order j)) -> (forall i,live i ->memory t(Yb6 moved i(n2w 16))=memory s(Yb6 nodes i(n2w 16))) ->Yd0L(memory t)moved fresh pos live tag bits.
Proof.
intros Rows Order Node j J;destruct(Rows j J)as(i&Addr&Live&Tag&Idx).
exists i;split;[rewrite Order by exact J;exact Addr|split;[exact Live|split;[exact Tag|]]].
unfold YgE;rewrite Node by exact Live;exact Idx.
Qed.
End QalT.
Module QalU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalK QaL QU QQ Qad QN QT Qae Qab.
Import SourceSemantics Parameters.
Import QalR QalS QalM QalO Qa9 QaJ Qat QeE QdQ Qdr QZ Qaa QaBv QHE QwX QQl QpY QnD QaBa Qfg Qbg QlA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdgX {F}(s t:state 64 F)old new slots:pool_links s old slots ->(forall i,List.In i slots ->memory t(Yb6 new i(n2w 0))=memory s(Yb6 old i(n2w 0))) ->pool_links t new slots.
Proof.
induction slots as[|i rest IH];intros Links Same;[exact I|].
destruct Links as(Head&Tail);split;[unfold YfZ;rewrite Same by(now left);exact Head|].
apply IH;[exact Tail|intros;apply Same;now right].
Qed.
Definition YdgY row hp keys nodes order:table_instance:= {|Yo:=hp;Yaw:=Yaw row;table_lanes:=table_lanes row;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=array_half(table_arrays_at row)|}|}.
Import Qsd QalT QaZx Qaa1.
Definition YdgZ {F}(strong:bool)(s:state 64 F)row pos next live slots:=let tab:=Yo row in let a:=table_arrays_at row in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw row in let stride:=table_stride row in let cap:=Yde a in YdN s tab(array_keys a)ns ord pos size stride cap/\ Ydd s tab(YrD slots)next cap stride/\ Yw2 s tab ns next live slots/\YuK pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\ ((pos=n2w 0/\YeB s tab/\forall i,~live i) \/(0<w2n pos/\exists root tag,Ywt s tab ns ord root size pos cap live tag(fun i=>slot_address(array_keys a)i stride) /\ (if strong then journal_parent_links(memory s)ns root(n2w size*n2w 8)%w live tag/\ Yd0L(memory s)ns ord pos live tag(n2w size*n2w 8)%w else True))).
Theorem Ydga(strong:bool) {F}(s t:state 64 F)hp row ret pos next live slots:mapped s ->Ybl s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "t")(Yo row) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->YdgZ strong s row pos next live slots ->exists keys nodes ord stop,ret=ValWord hp/\Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ (sourceBase<=w2n hp/\aligned 3 keys/\aligned 3 nodes/\aligned 3 ord/\w2n ord+(Yde(table_arrays_at row)+1)*8<=w2n stop) /\ YdgZ strong t(YdgY row hp keys nodes ord)pos next live slots/\ (forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run(Layout&Head&Pool&Balance&Nx&Bound&Shape).
destruct(YdgS s t hp row ret M Ready H Al L T Run)as(R&Images&Header&Older).
pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Endian.
pose proof(YdgR s hp row M Ready)as(At0&Low0&Cap0&St0&_).
destruct Ready as(Base&Width&Wide&Min&Akeys&Anodes&Aorder&End&_).
set(tab:=Yo row)in*;set(a:=table_arrays_at row)in*;set(cap:=Yde a)in*;set(lanes:=table_lanes row)in*;set(size:=Yaw row)in*.
change(table_stride row)with(8*lanes)in*.
destruct Layout as((Tn&No&Eo) &Tk&Kn&Pc&Sz&Len&Str&K&Nn&Count&O).
set(keys:=Yac hp(n2w 88)).
set(nodes:=Yac keys(n2w(8*((cap+1)*lanes)))).
set(ord:=Yac nodes(n2w(8*((cap+1)*4)))).
set(stop:=Yac ord(n2w(8*((cap+1)*1)))).
change(w2n keys+8*((cap+1)*lanes)<=w2n nodes<=w2n Yy/\Yan t hp 32 keys/\copied_words s t(array_keys a)keys((cap+1)*lanes) /\ w2n nodes+8*((cap+1)*4)<=w2n ord<=w2n Yy/\Yan t hp 40 nodes/\copied_words s t(array_nodes a)nodes((cap+1)*4) /\ w2n ord+8*((cap+1)*1)<=w2n stop<=w2n Yy/\Yan t hp 48 ord/\copied_words s t(array_order a)ord((cap+1)*1) /\Yn t stop)in Images.
destruct Images as(Kfit&KP&KC&Nfit&NP&NC&Ofit&OP&OC&Stop).
rewrite N.mul_1_r in OC.
assert(Kstart:w2n hp+88<=w2n keys).
{ destruct(Ydg7 s t tab hp cap(8*lanes)ret M H L Al At0 Low0 T Cap0 St0 Run)as(_&_&_&_&Fit&_);exact(proj1 Fit). }
assert(Ak:aligned 3 keys)by apply aligned_align;assert(An:aligned 3 nodes)by apply aligned_align;assert(Ao:aligned 3 ord)by apply aligned_align.
assert(B:sourceBase<=w2n hp)by lia.
assert(Ranges:Ynf hp nodes ord cap)by(unfold Ynf;lia).
assert(HeaderCell:forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->forall w,Yl s tab(8*i)=Word w ->Yan t hp(8*i)w).
{ intros i I I4 I5 I6 w V;split;[rewrite(proj2 Mt);apply Y7L;change scratchStart with(w2n Yy);try(rewrite Yq by(pose proof(w2n_lt keys);lia);lia);apply Ybba;[exact Al|lia|pose proof(w2n_lt keys);lia]|].
unfold Yl;rewrite Header by assumption;exact V. }
assert(Node:=YdgU s t(array_nodes a)nodes cap Mt ltac:(lia)ltac:(change scratchStart with(w2n Yy);lia)An NC).
assert(Order:=YdgT s t(array_order a)ord cap OC).
assert(Bits:=YdgV s t(array_keys a)keys cap lanes size M Mt Endian Akeys Ak ltac:(lia)ltac:(change scratchStart with(w2n Yy);nia)ltac:(lia)ltac:(change scratchStart with(w2n Yy);nia)Sz KC).
assert(Span:w2n ord+(cap+1)*8<=w2n stop)by lia.
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[apply aligned_align|split;[exact(proj2 Ofit)|split;[exact(conj B(conj Ak(conj An(conj Ao Span))))|split;[|exact Older]]]]]].
assert(Slot:forall i v,i<11 ->i<>4 ->i<>5 ->i<>6 ->Yan s tab(8*i)v ->Yan t hp(8*i)v).
{ intros i v A D E G[_ V];exact(HeaderCell i A D E G v V). }
assert(Len':Yan t hp 0(n2w size))by exact(Slot 0 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Len).
assert(S':Yan t hp 8(n2w(8*lanes)))by exact(Slot 1 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Str).
assert(C':Yan t hp 24 pos)by exact(Slot 3 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Count).
assert(KeySpace:w2n keys+(cap+1)*(8*lanes)<=w2n nodes)by nia.
split;[exact(conj Ranges(conj Kstart(conj KeySpace(conj Pc(conj Sz(conj Len'(conj S'(conj KP(conj NP(conj C' OP))))))))))|].
assert(Head':Ydd t hp(YrD slots)next cap(8*lanes)).
{ intros off v Case;pose proof(Head off v Case)as P;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];first[exact(Slot 9 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|exact(Slot 8 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|exact(Slot 10 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|exact S']. }
split;[exact Head'|split].
- destruct Pool as(Free&ND&All&Links);split;[apply Head';left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(YdgX s t(array_nodes a)nodes slots Links);intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In)).
exact(proj1(Node i 0 ltac:(lia)(or_introl eq_refl))).
- split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Z&Empty&None)|(Pos&root&tag& (Idx&Part&Prefix) &Journal)].
+left;split;[exact Z|split;[|exact None]];exact(proj2(HeaderCell 7 eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_ Empty)).
+right;split;[exact Pos|exists root,tag];destruct Idx as(_&_&_&_&_&_&Root&Tree&Rows).
assert(Root':Yan t hp 56 root)by exact(Slot 7 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Root).
split.
2:{ destruct strong;[|exact Logic.I];destruct Journal as(Parents&OrderIx);split.
- apply(copied_journal_parents s(memory t)(array_nodes a)nodes root _ live tag Parents(proj1 Tree)(proj1(proj2 Tree))).
intros i off Alive In;pose proof(Bound i Alive);exact(proj1(Node i off ltac:(lia)In)).
- apply(YdgW s t(array_nodes a)nodes(array_order a)ord pos _ live tag OrderIx); [intros;apply Order;lia|intros i Alive;pose proof(Bound i Alive);exact(proj1(Node i 16 ltac:(lia)ltac:(cbn;auto)))]. }
split.
*split;[exact Ranges|split;[exact Pc|split;[exact Len'|split;[exact C'|split;[exact NP|split;[exact OP|split;[exact Root'|split]]]]]]].
-- apply(Ybak s t(array_nodes a)nodes _ _ _ _ _ Tree);intros i off Alive In;pose proof(Bound i Alive).
destruct(Node i off ltac:(lia)In);auto.
-- intros j J;destruct(Rows j J)as(i&Mem&Alive);exists i;split;[rewrite Order by lia;exact Mem|exact Alive].
*pose proof(proj1 Tree)as Tree0;rewrite word_mul_n2w in Tree0.
apply(Ybbo s t(array_nodes a)nodes(n2w(size*8))live tag Tree0(fun i=>slot_address(array_keys a)i(8*lanes))(fun i=>slot_address keys i(8*lanes))); [| |exact Part|exact Prefix].
-- intros i side Alive _;pose proof(Bound i Alive);unfold Ylv;destruct side; [rewrite(proj1(Node i 16 ltac:(lia)ltac:(cbn;auto)))|rewrite(proj1(Node i 8 ltac:(lia)ltac:(cbn;auto)))];reflexivity.
-- intros i q Alive _ Cut;pose proof(Bound i Alive);apply Bits;[lia|rewrite w2n_n2w in Cut;pose proof(N.Div0.mod_le(size*8)(dimword 64));lia].
Qed.
Lemma Ydgb {F}(strong:bool)(s:state 64 F)hp row:Ybl s hp row ->(if strong then YEv s row else True) ->exists pos next live slots,YdgZ strong s row pos next live slots.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct strong.
- intros[Empty|(p&n&ls&tag&free&root&Pos&L&H&P&B&N&V& (Idx&Parents&Rows) &Part&Prefix)].
+exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(_&root&tag&Idx&_)];[left;exact E|exfalso].
destruct Idx as(_&_&_&_&_&_& [_ Cell] & (_&Root&_) &_).
unfold YeB in Empty;rewrite Empty in Cell;injection Cell as<-;specialize(Bound _ Root);change(w2n(n2w 0:word 64))with 0 in Bound;lia.
+exists p,n,ls,free;split;[exact L|split;[exact H|split;[exact P|split;[exact B|split;[exact N|split;[exact V|]]]]]].
right;split;[exact Pos|exists root,tag;exact(conj(conj Idx(conj Part Prefix))(conj Parents Rows))].
- intros _;exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(P&root&tag&Ix)];[left;exact E|right;split;[exact P|exists root,tag;exact(conj Ix Logic.I)]].
Qed.
Theorem Ydgc {F}(strong:bool)(s t:state 64 F)hp row ret:mapped s ->Ybl s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "t")(Yo row) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) -> (if strong then YEv s row else True) ->exists keys nodes ord stop,ret=ValWord hp/\Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ let copied:=YdgY row hp keys nodes ord in Ybl t stop copied/\(if strong then YEv t copied else True) /\ (forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run Mode.
destruct(Ydgb strong s hp row Ready Mode)as(pos&next&live&slots&Input).
destruct(Ydga strong s t hp row ret pos next live slots M Ready H Al L T Run Input)as(keys&nodes&ord&stop&R&Stop&Az&E& (B&Ak&An&Ao&End) & (Lay&Head&Pool&Bal&Nx&Bound&Shape) &Old).
destruct Ready as(_&Width&Wide&Min&_).
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[exact Az|split;[exact E|split]]]].
- split;[exact B|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[Empty|(Pos&root&tag&Ix&J)];[left;exact Empty|right;split;[exact Pos|exists root,tag;exact Ix]].
- split;[|exact Old];destruct strong;[|exact Logic.I].
destruct Shape as[(_&Empty&_)|(Pos&root&tag& (Idx&Part&Prefix) &Parents&Rows)];[left;exact Empty|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound(conj(conj Idx(conj Parents Rows))(conj Part Prefix))))))))].
Qed.
End QalU.
Module QalV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import extra.
Import QalU Qpl QaJ Qat Qa9 QcU Qsd Qbt Qam SiteTracker QJ Qe0 QZ Qau QCK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YCu:prog 64:=match Yh guestFn_compute_state_root with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example copy_decl:FLOOKUP Yi(strlit "htab_copy")=Some([(strlit "t",One)],(Yh guestFn_htab_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ydgd {F}(s t:state 64 F)hp row:Ybl s hp row ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Ybl t hp row.
Proof.
intros(Base&Width&Wide&Content)D End Mem;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t hp hp _ _ _(table_lanes row)_ Content(N.le_refl _)Width eq_refl D End).
intros;now rewrite Mem.
Qed.
Local Lemma Ydge {F} k sh f args tail(s caller:state 64 F)target:target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)s target caller ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let u:=set_var k val(set_locals(locals s)z)in lreach(DecCall k sh f args tail)s tail u/\lreach tail u target caller.
Proof.
intros Diff Visit;destruct(lreach_first _ _ _ _ Visit)as[(Eq&_)|(q&u&Edge&Tail)];[contradiction|].
inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[exact(lrs _ _ _ _ _ _(lr0 _ _)Edge)|eassumption]]].
Qed.
Theorem Ydgf(strong:bool) {F}(s caller:state 64 F)hp row bs target: (if strong then YEv s row else True) ->mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ybl s hp row ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72(Yo row) ->target<>Yh guestFn_compute_state_root ->lreach(Yh guestFn_compute_state_root)s target caller ->exists u copied stop,Yo copied=hp/\Yaw copied=Yaw row/\Ya u(strlit "cache")hp/\ mapped u/\Yn u stop/\aligned 3 stop/\w2n stop<=w2n Yy/\Ybl u stop copied/\(if strong then YEv u copied else True) /\ (forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\lreach(Yh guestFn_compute_state_root)s YCu u/\lreach YCu u target caller.
Proof.
intros Link M H Al L Ready Bs[Dom Slot]Inside Visit.
assert(Arg:eval s(Ybc(strlit "bs")72)=Some(ValWord(Yo row))).
{ unfold Ybc;cbn[eval];rewrite(YdQ _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold Yl in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(Ydge _ _ _ _ _ s caller target Inside Visit)as(body&ls&rt&val&z& (vs&Args&Lookup&_) &Body&Step&Tail).
change(OPT_MMAP(eval s)[Ybc(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ copy_decl Lookup)as(q& [= <-] &T& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:Ybl en hp row)by exact(Ydgd s en hp row Ready eq_refl eq_refl eq_refl).
assert(Len:if strong then YEv en row else True).
{ destruct strong;[exact(proj2(Yh6 s en hp row eq_refl eq_refl eq_refl(conj Ready Link)))|exact Logic.I]. }
destruct(Ydgc strong en z hp row val M Ren H Al L T Body Len)as(keys&nodes&ord&stop& -> &Hz&Az&Limit&Rc&Journal&Old).
set(u:=set_var(strlit "cache")(ValWord hp)(set_locals(locals s)z))in*.
exists u,(YdgY row hp keys nodes ord),stop;split;[reflexivity|split;[reflexivity|split]].
- unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(J:if strong then YEv u(YdgY row hp keys nodes ord)else True).
{ destruct strong;[exact(proj2(Yh6 z u stop _ eq_refl eq_refl eq_refl(conj Rc Journal)))|exact Logic.I]. }
exact(conj(YI _ _ _ _ Body M)(conj Hz(conj Az(conj Limit(conj(Ydgd z u stop _ Rc eq_refl eq_refl eq_refl)(conj J(conj Old(conj Step Tail)))))))).
Qed.
Import QeS.
Lemma Ydgg {F}(u s:state 64 F)hp q:Ya u(strlit "cache")hp ->lreach YCu u q s ->Ya s(strlit "cache")hp.
Proof.
intros Addr Site;unfold Ya;rewrite(YjI(strlit "cache")YCu u q s ltac:(vm_compute;reflexivity)Site);exact Addr.
Qed.
Lemma Ydgh {F}(s:state 64 F)hp row base bytes word:Ybl s hp row ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(Yo row) ->YD base bytes word ->Ydg2 hp row word.
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Low Size Early Word.
exists base,bytes;split;[exact Low|split;[exact Size|split;[lia|split;[|exact Word]]]].
unfold YoY,YU;repeat split;left;lia.
Qed.
End QalV.
Module Qfz.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QbK Qd0 QJ Qaq Qbo Qaj QN SiteTracker Qf0 QaV QGV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yqe(p:prog 64):bool:=match p with|Skip|Assign Local _ _|panLang.Return _|Raise _ _=>true|_=>false end.
Definition Yhc {F}(root:prog 64)(start:state 64 F) (P:state 64 F->Prop)site f args:=forall s body ls rt r t,lreach root start site s ->P s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->P t.
Lemma Ytz {F} root(start:state 64 F)P site f args:YcR root start P site f args ->Yhc root start P site f args.
Proof.
intros Frame s body ls rt r t At.
exact(Frame s body ls rt r t(Y8 _ _ _ _ At)).
Qed.
Section LexicalInvariant.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis code_start:code start=Yi.
Variable callee:funname->bool.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->Yhc root start P p f args.
Local Definition Yyn p:=forall s r t,lreach root start p s ->P s ->evaluate(p,s)=(r,t) ->YaX r ->P t.
Local Lemma Ydgi p:Yqe p=true ->Yyn p.
Proof.
intros Check s r t At Own Run _.
assert(Read:YmY(fun _=>false)p=true).
{ destruct p;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.YmY Qab.YmY];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false)).
{ unfold read_env;intros f Impossible;discriminate Impossible. }
exact(same s t(YgH _ NoCalls p Read s t r(Ydb _ _ _ _ code_start At)Run)Own).
Qed.
Local Lemma Ydgj g p:ordinary_with_bytes p=true ->Yyn p ->Yyn(While g p).
Proof.
intros Safe Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection Run as<- <-;contradiction].
destruct(negb _)eqn:On;[|injection Run as<- <-;exact Own].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(lrs _ _ _ _ _ _ At(l_wbody g p s w G Nz Tick))as Inside.
pose proof(same s(dec_clock s)eq_refl Own)as Entry.
destruct(evaluate(p,dec_clock s))as[[v|]u]eqn:B.
- pose proof(YfU p Safe _ _ _ B)as Ord;destruct v;try contradiction;injection Run as<- <-;exact(Body _ _ _ Inside Entry B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in*;lia).
exact(IH(clock u)L u eq_refl r t(lrs _ _ _ _ _ _ At(l_wnext g p s w None u G Nz Tick B(or_introl eq_refl))) (Body _ _ _ Inside Entry B Logic.I)Run Flow).
Qed.
Local Lemma Ydgk key sh f args p:Yhc root start P(DecCall key sh f args p)f args ->Yyn p ->Yyn(DecCall key sh f args p).
Proof.
intros Call Tail s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[o v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont key sh f args p s body ls rt value u Enter B A C))as AtNext.
apply(same v);[reflexivity|].
exact(Tail next o v AtNext(same u next eq_refl(Call _ _ _ _ _ _ At Own Enter B Logic.I))Post Flow).
- injection Run as<- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.
Local Lemma Ydgl dst f args:local_destination dst=true ->Yhc root start P(panLang.Call(Some(dst,None))f args)f args ->Yyn(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Call s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
pose proof(Call _ _ _ _ _ _ At Own Enter B Logic.I)as Frame.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in Run;injection Run as<- <-;match goal with|-P ?z=>exact(same u z eq_refl Frame)end.
- injection Run as<- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.
Local Lemma Ydgm p:Yfm Yqe callee p=true ->Yyn p.
Proof.
induction p.
all:cbn[Yfm Yqe].
all:try lazymatch goal with|- false=true ->_=>intro Check;discriminate Check end.
all:try lazymatch goal with|- true=true ->Yyn ?leaf=>intro Check;exact(Ydgi leaf Check)end.
all:try lazymatch goal with|- context[match ?place with Local=>_|Global=>_ end] =>destruct place;intro Check;[apply Ydgi;reflexivity|discriminate Check]end.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as<- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+injection Run as<- <-;exact(IHp1 A s _ u Left Own L Flow).
+exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K&B);apply Ydgj;[exact K|auto].
- lazymatch goal with|- (match ?kind with _=>_ end)=true ->_=>destruct kind as[[dst[handler|]]|]end.
+intro Check;discriminate Check.
+rewrite andb_true_iff;intros(L&K).
apply Ydgl;[exact L|apply calls;[exact K|split;reflexivity]].
+intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K&Q);apply Ydgk;[apply calls;[exact K|split;reflexivity]|auto].
Qed.
Theorem Ydgn q t:Yfm Yqe callee root=true ->P start ->lreach root start q t ->P t.
Proof.
intros Check Init At.
assert(Both:Yfm Yqe callee q=true/\P t).
{ induction At as[|p s q t At(Q&Own)Edge];[auto|].
destruct Edge;cbn[Yfm Yqe]in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(Ydgm p A s None u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s(dec_clock s)eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[Yfm Yqe];now rewrite Ord,B|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+exact(Ydgm p B(dec_clock s)None u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1)) (same s(dec_clock s)eq_refl Own)H2 Logic.I).
+pose proof(YfU p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u(set_var key val(set_locals(locals s)u))eq_refl).
exact(calls(DecCall key sh f args q)f args Ready(conj eq_refl eq_refl)s body ls rt(Some(panSem.Return val))u At Own H H0 Logic.I). }
exact(proj2 Both).
Qed.
End LexicalInvariant.
End Qfz.
Module QalW.
Import Base Classical.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav SiteTracker QeS QJ Qaf Qaq QN QT.
Local Definition Ydgo:=Yh guestFn_compute_state_root.
Local Definition no_mark(_:prog 64):=false.
Local Definition Ydgp:=fun f=>negb(existsb(fun g=>bool_decide(f=g))(map strlit["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).
Local Definition Ydgq(p:prog 64):bool:=match allcalls(strlit "mpt_from_witness")p with[]=>true|_=>false end.
Local Definition Ydgr(d:funname*(list(varname*shape)*(prog 64*shape))) :=negb(Ydgp(fst d)) ||Ydgq(fst(snd(snd d))).
Local Example replay_call_closure:forallb(YaD no_mark Ydgp)(functions guestAst)=true/\ excludes_site no_mark Ydgp Ydgo=true/\ forallb Ydgr(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst.
Local Lemma Ydgs f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->Ydgp f=true ->allcalls(strlit "mpt_from_witness")p=[].
Proof.
intros Lookup Allowed.
unfold Yi in Lookup;rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)(proj2(proj2 replay_call_closure))_ Find)as Pass.
unfold Ydgr in Pass;cbn[fst snd]in Pass;rewrite Allowed in Pass.
unfold Ydgq in Pass.
destruct(allcalls(strlit "mpt_from_witness")p)eqn:Calls;[reflexivity|discriminate Pass].
Qed.
Local Opaque evaluate Yi.
Theorem Ydgt {F}(en site:state 64 F)q args:code en=Yi ->reached Ydgo en q site ->YJ q(strlit "mpt_from_witness")args ->lreach Ydgo en q site.
Proof.
intros Code Visit Here.
destruct(YOu _ _ _ _ Visit)as[Local|(p&s&f&actual&b&ls&sh&Route&Call&Enter&Path)];[exact Local|].
destruct replay_call_closure as(Closed&Base&_).
assert(Safe:forall p u,reached Ydgo en p u ->excludes_site no_mark Ydgp p=true).
{ intros cmd u Trace;induction Trace;[exact Base|].
exact(Yy5 _ _ Closed _ _ _ _(YN _ _ Code _ _ Trace)H IHTrace). }
pose proof(Safe _ _ Route)as Pass.
assert(Allowed:Ydgp f=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[<- _];try destruct o as[[dst[[tag[key handler]]|]]|];cbn[excludes_site no_mark negb]in Pass;repeat rewrite andb_true_iff in Pass;tauto. }
destruct Enter as(vs&_&Lookup&_).
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ Route)in Lookup.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:Found;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Ygi _ _ _ _ _ _ Path Here)as Mentioned.
rewrite(Ydgs f ps body ret Found Allowed)in Mentioned.
contradiction.
Qed.
End QalW.
Module QalX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qfz Qdx QalW SiteTracker Qaq QJ Qaj QN QT QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition Ydgu(f:funname):bool:=List.existsb(fun name=>bool_decide(f=name))(List.map strlit["htab_copy";"htab_new";"htab_item";"htab_has";"htab_set";"ws_storage_root_of";
"mpt_from_witness";"alloc";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";
"memcpy";"mpt_set";"mpt_root";"ws_get_account_optional";"htab_get";
"encode_account";"cache_get_root"]).
Example replay_invariant_checked:Yfm Yqe Ydgu replay_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yrt {F}(en:state 64 F)(ws:word 64)(hi:N)(s:state 64 F):Prop:=YaJ(w2n ws)(globals s) /\ forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory en a.
Lemma Ydgv {F}(en s t:state 64 F)ws hi:Yx t=Yx s ->Yrt en ws hi s ->Yrt en ws hi t.
Proof.
intros Frame Own;unfold Yrt.
rewrite(f_equal fst Frame:memory t=memory s),(f_equal snd Frame:globals t=globals s).
exact Own.
Qed.
Definition Ydgw {F}(en:state 64 F)ws hi:Prop:=forall p f args,Ydgu f=true ->YJ p f args ->Yhc replay_body en(Yrt en ws hi)p f args.
Theorem Ydgx {F}(en site:state 64 F)ws hi q args:code en=Yi ->YaJ(w2n ws)(globals en) ->Ydgw en ws hi ->reached replay_body en q site ->YJ q(strlit "mpt_from_witness")args ->Yrt en ws hi site.
Proof.
intros Code Alloc Calls At Here.
pose proof(Ydgt en site q args Code At Here)as Local.
refine(Ydgn replay_body en(Yrt en ws hi) (fun s t Frame Own=>Ydgv en s t ws hi Frame Own)Code Ydgu Calls q site _ _ Local).
- exact replay_invariant_checked.
- exact(conj Alloc(fun _ _ _=>eq_refl)).
Qed.
End QalX.
Module QalY.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QalJ Qbt QaB Qab QaM QJ QN QT QQ QaY Qae Qad Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydgy {F}(s t:state 64 F)key de se tail hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy -> (forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->evaluate(DecCall key One(strlit "alloc")[de] (Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->exists n u last,eval s de=Some(ValWord n) /\ mapped u/\Yn u(Yac hp n) /\w2n hp+w2n n<=w2n(Yac hp n) /\ w2n(Yac hp n)<=w2n Yy/\ globals u=(globals s|+ (strlit "heap_ptr",ValWord(Yac hp n))) /\ locals u=(locals s|+ (key,ValWord hp)) /\ (forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\ evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros Map Heap Limit Size Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&sh&value&allocated&done_&Args&Lookup&Alloc&After& ->).
rewrite(proj1 Map)in Lookup.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lookup)as(n& -> &Nloc& ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as<-;exact E. }
destruct(Yd8(set_locals ls(dec_clock s))allocated n value(proj1 Map)Nloc Alloc)as(p&Old&Space&Top& -> &Memory&Globals).
change(Yn s p)in Old;unfold Yn in Old,Heap;rewrite Heap in Old;injection Old as<-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in*.
destruct(YaG(discard "memcpy"[Var Local key;se;de])tail before done_ ret eq_refl After)as(u&Copy&TailRun).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(Ydg0 before u _ _ _ hp n Mb Destination Length ltac:(lia)Copy)as(Frame&Writes).
assert(Gu:globals u=(globals s|+ (strlit "heap_ptr",ValWord(Yac hp n))))by exact(eq_trans Frame Globals).
exists n,u,done_;split;[exact Nval|split;[exact(YI _ _ _ _ Copy Mb)|split]].
- unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[exact Space|split;[exact Top|split;[exact Gu|]]].
split.
+rewrite(Yil _ _ _ _ Copy);reflexivity.
+split;[|exact(conj TailRun eq_refl)].
intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
Qed.
End QalY.
