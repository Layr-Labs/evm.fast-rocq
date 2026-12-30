From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0007 ProofBatch0004 ProofBatch0009 ProofBatch0008 ProofBatch0005 ProofBatch0006 ProofBatch0012 ProofBatch0028 ProofBatch0036 ProofBatch0024 ProofBatch0018 ProofBatch0014 ProofBatch0026 ProofBatch0022 ProofBatch0015 ProofBatch0025 ProofBatch0027 ProofBatch0035 ProofBatch0016 ProofBatch0023 ProofBatch0045 ProofBatch0042 ProofBatch0037 ProofBatch0019 ProofBatch0043 ProofBatch0011 ProofBatch0030 ProofBatch0041 ProofBatch0033 ProofBatch0013 ProofBatch0020 ProofBatch0038 ProofBatch0044 ProofBatch0039 ProofBatch0029 ProofBatch0031 ProofBatch0034 ProofBatch0010 ProofBatch0017 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require option.

Module Qags.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Lemma YfMk {F} root(start s t:state 64 F)key sh e q exn:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists val last,eval s e=Some val /\reached root start q(set_var key val s) /\
evaluate(q,set_var key val s)=(Some(Exception(strlit "EvmErr")exn),last).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> _;exists v,u;split;[reflexivity|split;[eapply reached_child;[exact At|apply dec_run;assumption]|exact R]].
Qed.
Lemma YgKv {F} vk k e q(s t:state 64 F)exn:
evaluate(Seq(Assign vk k e)q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists u,evaluate(Assign vk k e,s)=(None,u) /\evaluate(q,u)=(Some(Exception(strlit "EvmErr")exn),t) /\
(vk=Global ->locals u=locals s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign vk k e,s))as[[r|]u]eqn:R.
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;congruence.
- exists u;split;[reflexivity|split;[exact E|intro G;subst vk]].
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;injection R as <-;reflexivity.
Qed.
Theorem YlUZ {F}(s t:state 64 F)rec kind exn:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yj s rec 16=panSem.Word kind ->kind<>n2w 2 ->
evaluate(finish_body,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists d z,reached finish_body s YdO d /\Ya d(strlit "kind")kind /\evaluate(YdO,d)=(Some(Exception(strlit "EvmErr")exn),z).
Proof.
intros Cur Kind NC E;pose proof(reached_root finish_body s)as At.
Ltac open_field At E value read :=
let z:=fresh "last" in let Site:=fresh "site" in let T:=fresh "tail" in
destruct(YfMk _ _ _ _ _ _ _ _ _ At E)as(value & z & read & Site & T);clear E At;rename T into E;rename Site into At.
open_field At E r R;change(FLOOKUP(globals s)(strlit "cur_cont")=Some r)in R;rewrite Cur in R;injection R as <-.
open_field At E child C;open_field At E parent P;open_field At E k K.
lazymatch type of K with eval ?st _=Some _=>assert(Re:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec 16 kind k Re Kind K)as -> end.
do 7(let x:=fresh "field" in let B:=fresh "read" in open_field At E x B).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
assert(Ke:Ya entry(strlit "kind")kind)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Skip:evaluate(Yco,entry)=(None,entry)).
{ assert(G:eval entry(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ke;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity. }
rewrite evaluate_eqn;cbn[evaluate_body Yco drop_declarations Yh guestFn_finish_child body];rewrite G;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of E with evaluate(Seq ?first ?q,entry)=_=>change first with Yco in E;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run Yco q _ _ Skip))as A1 end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
destruct(YgKv _ _ _ _ _ _ _ E)as(u & Ev & Tail & Lu).
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ Ev))as A2.
destruct(YgKv _ _ _ _ _ _ _ Tail)as(d & Prev & Dispatch & Ld).
lazymatch type of Dispatch with evaluate(_,d)=(_,?z)=>exists d,z end;split;[exact(reached_child _ _ _ _ _ _ A2(seq_right_run _ _ _ _ Prev))|split;[unfold Ya;rewrite(Ld eq_refl),(Lu eq_refl);exact Ke|exact Dispatch]].
Qed.
End Qags.

Module QYE.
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
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import Qgb Qa0 QwA.
Import Qa8 Qbl Qvf Qb1R Qags.
Definition YWd n:exp 64:=panLang.RStruct[panLang.Const(n2w n);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
End QYE.

Module QXk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qap QaP Qdd Qcpr QZI QRS QQ QbP QdK Qat QaC QY QN Qbz.
Open Scope N_scope.
Fixpoint pointer_suffix n(p:prog 64):prog 64:=match n with O=>p|S k=>match p with
|Seq _ b|DecCall _ _ _ _ b=>pointer_suffix k b|_=>Skip end end.
Fixpoint pointer_bindings n(p:prog 64):bool:=match n with O=>true|S k=>match p with
|Seq a b=>YcRi a && framed(strlit "e")a &&framed(strlit "msg")a &&pointer_bindings k b
|DecCall name _ _ _ b=>negb(bool_decide(strlit "e"=name)) &&negb(bool_decide(strlit "msg"=name)) &&pointer_bindings k b
|_=>false end end.
Definition YdMu {F} p:=forall(s t:state 64 F)child msg ret,mapped s ->
YdS(w2n child)(globals s) ->Ya s(strlit "e")child ->Ya s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t child 112=panSem.Word msg.
Local Opaque evaluate Yi Ybpy.
Lemma YkaT {F} n p:pointer_bindings n p=true ->arena_check Ybpy p=true ->
@YdMu F(pointer_suffix n p) ->@YdMu F p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:First;[injection Run as -> ->;exfalso;exact(YlT p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret(YP _ _ _ _ First M));try assumption.
+ exact(Yp8 _(YdIX _)_(YcL5 _)_ L _ _ _ M Ord First Logic.I).
+ unfold Ya;rewrite(Ybl _ _ E _ _ _ First Logic.I);exact Base.
+ unfold Ya;rewrite(Ybl _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret(YP _ _ _ _ Call M));try assumption end.
+ exact(YcL5 _ _ L _ _ _ _ Look(dec_clock st)z val M Ord Call).
+ unfold Ya;cbn[set_var set_locals locals];rewrite(Y0p _ _ _ _ E);exact Base.
+ unfold Ya;cbn[set_var set_locals locals];rewrite(Y0p _ _ _ _ Msg);exact Arg.
Qed.
Theorem Yh8m {F}:@YdMu F YaHk.
Proof.
apply(YkaT 15 YaHk eq_refl constructor_order_checked).
change(@YdMu F after_bitmap);intros s t child msg ret M(fp & sp & Fp & Sp & Ord)E Msg Room Run.
exact(Yf0J s t fp child msg ret M(ex_intro _ sp(conj Fp(conj Sp Ord)))E Msg Room Run).
Qed.
End QXk.

Module QOX.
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
Import QN QT QU QNq Qmo Qa7 QaJ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcrL:=match YcrG with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YdEV {F}(s:state 64 F)l data cap:
Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "cap")cap ->
store_trace s l(ValWord l) [(0,data);(8,n2w 0);(16,cap)]YcrL.
Proof.
unfold Ya;intros Hl Hp Hcap;cbv[YcrL YcrG Yh guestFn_lst_new_scratch body store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Theorem YeK1 {F}(s t:state 64 F)fp sp rv:
code s=Yi ->Ya s(strlit "esz")(n2w 8) ->Ya s(strlit "cap")(n2w 4) ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->evaluate(Yh guestFn_lst_new_scratch,s)=(Some(panSem.Return rv),t) ->
exists l data,rv=ValWord l /\w2n fp<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n sp /\
FLOOKUP(globals t)Yzw=Some(ValWord fp) /\FLOOKUP(globals t)scratch_key=Some(ValWord data) /\
Yj t l 0=panSem.Word data /\Yj t l 8=panSem.Word(n2w 0) /\Yj t l 16=panSem.Word(n2w 4).
Proof.
intros Code Size Cap Fp Sp Ord Run.
destruct(YcAK(strlit "l")(Const(n2w 24))YcrG s t fp sp rv Code Fp Sp Ord eq_refl Run)
as(u & fin & l & bytes & [= <-] & L & M & Cu & Gu & Low & End & Mt & Gt & Tail).
assert(Fu:FLOOKUP(globals u)Yzw=Some(ValWord fp))by(rewrite Gu,FLOOKUP_UPDATE;exact Fp).
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord l))by(rewrite Gu,FLOOKUP_UPDATE;reflexivity).
set(mul:=Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64).
destruct(YcAK(strlit "p")mul YcrL u fin fp l rv Cu Fu Su Low eq_refl Tail)
as(v & z & data & sz & S & Lv & Mv & Cv & Gv & Floor & Fit & Mz & Gfin & Stores).
assert(Bytes:eval u mul=Some(ValWord(n2w 32))).
{ unfold mul;cbn[eval extra.OPT_MMAP];rewrite L,!FLOOKUP_UPDATE,Size,Cap;reflexivity. }
rewrite Bytes in S;injection S as <-.
assert(B:Ya v(strlit "l")l /\Ya v(strlit "p")data /\Ya v(strlit "cap")(n2w 4)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct B as(Vl & Vd & Vc).
destruct(Yah4 v v z _ _ _ _ rv eq_refl(YdEV v l data _ Vl Vd Vc)Stores)as(-> & Gz & Mem).
exists l,data;split;[reflexivity|split;[exact Floor|split;[exact Fit|split;[exact End|]]]].
rewrite Gt,Gfin,Gz,Gv,!FLOOKUP_UPDATE;split;[exact Fu|split;[reflexivity|]].
unfold Yj;rewrite Mt,Mz;repeat split; (rewrite Mem,YSp;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
End QOX.

Module Q2k.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRS.
Definition Ybyx {F} (limit:N) (p:prog 64):=forall(s t:state 64 F)fp floor e a ret,
mapped s -> scratch_below s fp floor -> Ya s(strlit "e")e -> w2n e+280<=dimword 64 ->
w2n floor<=w2n a<w2n e+limit -> evaluate(p,s)=(Some(panSem.Return ret),t) -> scratch_below t fp floor /\ memory t a=memory s a.
Lemma Ycad {F limit} off rhs p : limit<=w2n off<280 -> @Ybyx F limit p ->
@Ybyx F limit(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Safe s t fp floor e a ret M A E Room Band Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(Ybi _ _ _ _ Put)as(L & G).
assert(Au:scratch_below u fp floor)by(unfold scratch_below;rewrite G;exact A).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite L;exact E).
destruct(Safe u t fp floor e a ret(YP _ _ _ _ Put M)Au Eu Room Band Tail)as(At & Eq).
split;[exact At|rewrite Eq].
apply(Ysh s u(QU.increment(strlit "e")off)rhs(e+off)%w(w2n e+limit)M(Ybc _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma Yg00 {F limit} : @Ybyx F limit(panLang.Return(Var Local(strlit "e"))).
Proof. intros s t fp floor e a ret M A E Room Band Run;apply YLD in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma Ye4t {F limit} k f args tail : k<>strlit "e" -> @Ych2 F f args -> @Ybyx F limit tail ->
@Ybyx F limit(DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp floor e a ret M A E Room Band Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct(Call s u vs pc ls sh fp floor a v M A(proj1 Band)V L B)as(Au & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Eu:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact E).
destruct(Safe entry last fp floor e a ret(YP _ _ _ _ B M)Au Eu Room Band Tail)as(At & Eq).
split;[exact At|exact(eq_trans Eq Mem)].
Qed.
Lemma Yg0Z {F limit} k args tail : k<>strlit "e" -> @Ybyx F limit tail ->
@Ybyx F limit(Seq(Call(Some(Some(Local,k),None)) (strlit "htab_count")args)tail).
Proof.
intros Diff Safe s t fp floor e a ret M A E Room Band Run.
set(p:=Call(Some(Some(Local,k),None)) (strlit "htab_count")args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[ex|]u]eqn:Call.
{ injection Run as -> ->;exfalso;exact(YlT p eq_refl _ _ _ Call). }
assert(Eq:Yx u=Yx s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[vs|]in Call;try discriminate Call;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L in Call;try discriminate Call.
destruct(clock s=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct(evaluate(b,_))as[[res|]z]eqn:Body in Call;[destruct res|];try discriminate Call.
destruct(negb _)in Call;try discriminate Call;destruct(is_valid_value _ _ _ _)in Call;try discriminate Call;injection Call as <-.
rewrite(proj1 M)in L;exact(Ya7O _ _(@YgZ F)_ YdoG _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)Body). }
pose proof(f_equal snd Eq)as G;change(globals u=globals s)in G.
assert(Au:scratch_below u fp floor)by(unfold scratch_below;rewrite G;exact A).
pose proof(Ydih(strlit "e")k(strlit "htab_count")args ltac:(congruence)s e E)as Keep;unfold QZn.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct(Safe u t fp floor e a ret(YP _ _ _ _ Call M)Au Keep Room Band Run)as(At & Last).
split;[exact At|exact(eq_trans Last(f_equal(fun d=>fst d a)Eq))].
Qed.

Definition YfoF:=match after_bitmap with DecCall _ _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Theorem YcWQ {F}:@Ybyx F 96 YfoF.
Proof.
do 2(apply Ycad;[split;vm_compute;congruence|]).
apply(Ye4t(strlit "del")_ _ _ ltac:(discriminate) (@Ydm3 F)).
do 3(apply Ycad;[split;vm_compute;congruence|]).
apply(Ye4t(strlit "acc_n")_ _ _ ltac:(discriminate) (@YcMr F _)).
apply Ycad;[split;vm_compute;congruence|].
apply Yg0Z;[discriminate|].
do 4(apply Ycad;[split;vm_compute;congruence|]).
apply Yg00.
Qed.
End Q2k.

Module QSA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycny {F}(s:state 64 F)(e:word 64):=exists l data,
(exists fp,scratch_below s fp data) /\w2n data+32<=w2n l /\w2n l+24<=w2n e /\Yj s e 88=panSem.Word l /\Yj s l 0=panSem.Word data /\
Yj s l 8=panSem.Word(n2w 0) /\Yj s l 16=panSem.Word(n2w 4).
Theorem Yhy3 {F}(s t:state 64 F)fp e rv:
mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->Ycny t e.
Proof.
intros M(sp & Fp & Sp & Ord & Ceiling)Ev Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YeK1 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(YcM _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e /\Ya entry(strlit "logs")l)by
(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs).
destruct(YbE entry u _(Var Local(strlit "logs"))_ _(Ybc entry _ e(n2w 88)Base)Logs Store)as(_ & Pub & Other).
destruct(Ybi _ _ _ _ Store)as(Loc & Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YP _ _ _ _ Store(YP _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(YcWQ u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->Yj last l i=Yj z l i).
{ intros i I;unfold Yj;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- rewrite Yq by lia;lia. }
exists l,data;split.
- exists fp;exact(proj1(YcWQ u last fp data e(e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)).
- split;[exact Buf|split;[lia|]].
change(Yj last e 88=panSem.Word l /\Yj last l 0=panSem.Word data /\
Yj last l 8=panSem.Word(n2w 0) /\Yj last l 16=panSem.Word(n2w 4)).
split;[unfold Yj;rewrite Fr;[exact Pub|rewrite Yq by lia;lia]|].
rewrite !Fields by lia;auto.
Qed.
End QSA.

Module QXC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qap QaP Qdd Qcpr QZI QRS QQ QbP QdK Qat QaC QY QN Qbz.
Open Scope N_scope.
Import QXk Qac QSA.
Section ConstructorPost.
Context {F:Type} (observe:state 64 F->word 64->Prop).
Definition YbEv p:=forall(s t:state 64 F)child msg ret,mapped s ->
YdS(w2n child)(globals s) ->Ya s(strlit "e")child ->Ya s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->observe(Yl t)child.
Local Opaque evaluate Yi Ybpy.
Lemma Ydn8 n p:pointer_bindings n p=true ->arena_check Ybpy p=true ->
YbEv(pointer_suffix n p) ->YbEv p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:First;[injection Run as -> ->;exfalso;exact(YlT p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret(YP _ _ _ _ First M));try assumption.
+ exact(Yp8 _(YdIX _)_(YcL5 _)_ L _ _ _ M Ord First Logic.I).
+ unfold Ya;rewrite(Ybl _ _ E _ _ _ First Logic.I);exact Base.
+ unfold Ya;rewrite(Ybl _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret(YP _ _ _ _ Call M));try assumption end.
+ exact(YcL5 _ _ L _ _ _ _ Look(dec_clock st)z val M Ord Call).
+ unfold Ya;cbn[set_var set_locals locals];rewrite(Y0p _ _ _ _ E);exact Base.
+ unfold Ya;cbn[set_var set_locals locals];rewrite(Y0p _ _ _ _ Msg);exact Arg.
Qed.
End ConstructorPost.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Theorem Ycnp {F} (observe:state 64 F->word 64->Prop) (s t:state 64 F)msg ret:YbEv observe after_bitmap ->mapped s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\YdS(w2n child) (globals t) /\ YdJ child /\observe(Yl t)child.
Proof.
intros Post Map Msg Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u)by exact(YP _ _ _ _ Mark Map).
destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v)by exact(YP _ _ _ _ Mark' Mu).
destruct(Ya8 _ _ _ _ _ _ _ _ Next')as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YyY in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(YP _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(Yya(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=Ypx(n2w 280)p)in *.
assert(Order:YdS(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:YdJ child).
{ apply YkS.
+ exact(YbcS _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+ exact(YbcS _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(YWH _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(Yeji(w2n child)en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(Ydn8 observe 15 YaHk eq_refl constructor_order_checked Post en last'' child msg ret Mz Order Base K(proj1 Cells)Rest).
Qed.
Theorem YeuH {F}(s t:state 64 F)msg ret:
mapped s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\YdS(w2n child)(globals t) /\YdJ child /\Ycny t child.
Proof.
apply(Ycnp Ycny).
intros en z child m rv M(fp & sp & Fp & Sp & Ord)Base _ Room Run.
exact(Yhy3 en z fp child rv M(ex_intro _ sp(conj Fp(conj Sp Ord)))Base Room Run).
Qed.
End QXC.

Module Q0x.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import QgB Qdr.
Theorem YcRd {F} (s t:state 64 F)floor child parent kind msg ret :
code s=Yi -> child_arena s floor -> YpE s ->
Ya s(strlit "parent")parent -> Ya s(strlit "child")child ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(YaBd,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n floor) /\
(forall a,w2n floor<=w2n a -> memory t a=memory s a).
Proof.
intros C(fp & sp & Fp & Sp & Order & Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yya(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as <-.
specialize(Room Order);set(rec:=Ypx(n2w 104)sp)in *.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
destruct(Y2T v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev & Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(YcUA entry z rec parent prev child kind msg ret)as(_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(right;lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.
End Q0x.

Module QLw.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Import QXC Q0x Qmc QSA QRS.
Theorem YbeZ {F} (s t:state 64 F)parent kind msg ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ YdJ child /\
Ycny t child /\
(forall header buffer,Yj t child 88=panSem.Word header ->Yj t header 0=panSem.Word buffer ->
w2n rec+104<=w2n buffer).
Proof.
intros Map Ev Cont K Msg E.
destruct(YamZ s t ret(proj1 Map)E)as(_ & saved & CurSaved & EndOrder).
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YeuH entry u msg val Map eq_refl New)as(child & -> & Arena & Cells & l & data & (fp & sp & Fp & Sp & Ord) & Buf & Head & Pub & D & N & Cap).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n data) /\ (forall a,w2n data<=w2n a -> memory z a=memory u a)).
{ apply(YcRd v z data child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Ord)))) (Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Gap) & Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved))in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as <-.
exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
assert(Fields:Yj z child 88=panSem.Word l /\ Yj z l 0=panSem.Word data /\
Yj z l 8=panSem.Word(n2w 0) /\ Yj z l 16=panSem.Word(n2w 4)).
{ pose proof(proj1 Cells)as Room;unfold Yj in *.
rewrite !Keep by(rewrite Yq by lia;lia);auto. }
split.
- exists l,data;split.
+ destruct EndOrder as(lo & cursor & L & S & O).
exists lo,cursor;split;[exact L|split;[exact S|lia]].
+ exact(conj Buf(conj Head Fields)).
- change(forall header buffer,Yj z child 88=panSem.Word header ->
Yj z header 0=panSem.Word buffer ->w2n ptr+104<=w2n buffer).
destruct Fields as(H & B & _);intros header buffer PubHeader PubBuffer.
rewrite H in PubHeader;injection PubHeader as <-.
rewrite B in PubBuffer;injection PubBuffer as <-;exact Gap.
Qed.

Theorem YeuL {F} (s t:state 64 F)parent kind msg ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
YdJ child /\Ycny t child.
Proof.
intros M Parent Cont Kind Msg Run.
destruct(YbeZ s t parent kind msg ret M Parent Cont Kind Msg Run)
as(child & rec & Value & Active & Current & Gap & Cells & Logs & _).
exists child,rec;exact(conj Value(conj Active(conj Current(conj Gap(conj Cells Logs))))).
Qed.
End QLw.

Module Qbjo.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import QaF QcW Qhz Qb1 QLw QaL QSA QbF QbK Q15.
Definition Ybeg(child:word 64)(field:N)(handle:word 64)(count:N):heap_assertion:=
Yayp(Yij(child+n2w field)%w(panSem.Word handle))
(Yij(handle+n2w count)%w(panSem.Word(n2w 0))).
End Qbjo.

Module Qaqi.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY.

Import QcZ Qbh QgS QaF.
Import QbRA QbRB QJ Qaa.
Import Qap QZ Qdr QaL Qbjo QKb.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->YzZ parent a.
Proof. intros P Low i[<-|[<-|[<-|[<-|[]]]]]Eq;subst a;rewrite Yq in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
Yh8(cells(Ybeg child field handle count))(fun a=>~YzZ parent a).
Proof.
intros Fd H Kid P a[A|A]Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite Yq by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite Yq by lia;lia.
Qed.
End Qaqi.

Module QxF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QQ Qab QcCk Qcz QAB Qbq QjL Qeq Qap Qhz QY QU Q15 QbmP QaSl.
Open Scope N_scope.
Import QuS QdS QoZ QT7.
Import QYE Qvf Qbh QaY Qyl Qat Qaa Qa0.
Import Qaqi Qm5 Qbjo QaL QKb QcZ Qb1 Qak QU QaP Qce Qah QbK QbF.
Definition Yb5W {F}(s:state 64 F)parent prev tail:=
exists base sp cap,Yj s parent 8=panSem.Word base /\Yj s parent 16=panSem.Word sp /\
Yj s parent 232=panSem.Word cap /\YaPO parent prev tail base(w2n cap) /\
w2n base+32*w2n cap<=w2n parent /\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base).



Definition Yh3 {F}(s:state 64 F)parent:=
Ybh s parent 16<Ybh s parent 232 /\Ybh s parent 232<=1024.
End QxF.

Module QuE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QQ Qab QcCk Qcz QAB Qbq QjL Qeq Qap Qhz QY QU Q15 QbmP QaSl.
Open Scope N_scope.
Import QuS QdS QoZ QT7.
Import QYE Qvf Qbh QaY Qyl Qat Qaa Qa0.
Import Qaqi Qm5 Qbjo QaL QKb QcZ Qb1 Qak QU QaP Qce Qah QbK QbF.
Import QxF QbA Qadt.
Definition YdbU(m:QLr.YCi)parent prev tail:=
let base:=Y8 m parent 8 in let height:=w2n(Y8 m parent 16)in
let cap:=w2n(Y8 m parent 232)in let stop:=w2n base+32*cap in
YdYS parent prev tail base cap &&(height<?cap)&&(cap<=?1024)&&(stop<=?w2n parent) &&
((stop<=?w2n prev)||(w2n prev+104<=?w2n base)).
Lemma Ya99 {F}(s:state 64 F)parent prev tail:
YdbU(memory s)parent prev tail=true <->Yb5W s parent prev tail /\Yh3 s parent.
Proof.
unfold YdbU;rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!N.leb_le,N.ltb_lt,Ye96.
set(m:=memory s);set(base:=Y8 m parent 8);set(sp:=Y8 m parent 16);set(cap:=Y8 m parent 232).
assert(B:Yj s parent 8=panSem.Word base)by apply loaded_word.
assert(H:Yj s parent 16=panSem.Word sp)by apply loaded_word.
assert(C:Yj s parent 232=panSem.Word cap)by apply loaded_word.
unfold Yh3,Ybh;rewrite H,C;cbn.
split.
- intros((((Bank & Room) & Limit) & Below) & Side);split;[exists base,sp,cap;auto 8|auto].
- intros((ptr & h & c & Ptr & Height & Capacity & Bank & Below & Side) & Room & Limit).
rewrite B in Ptr;injection Ptr as <-;rewrite H in Height;injection Height as <-;rewrite C in Capacity;injection Capacity as <-;auto 8.
Qed.
End QuE.

Module Qj3.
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
Import Qag QU QQ QY Qhz QcZ Qbq Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Definition Ybm:=Yh guestFn_generic_call.
Example begin_generic_shape:Ybm=
Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)).
Proof. reflexivity. Qed.
End Qj3.

Module Q33.
Import Base Classical.
Import words.
Import panSem.
Import QY.
Open Scope N_scope.
Definition YbG8(m:word 64 ->word_lab 64)(p:word 64)i:=theWord(m(p+n2w i)%w).
Lemma YeuA {F}(s:state 64 F)p i:Yj s p i=panSem.Word(YbG8(memory s)p i).
Proof. unfold Yj,YbG8;destruct(memory s(p+n2w i)%w);reflexivity. Qed.
End Q33.

Module Qb1S.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQy QTa Qrq QT QN QQ Qap QY Qvf QeN Qa9h Qgx QhF Qbc QaF QaX Qak Qat QeK Qhz Qbh Q33 Qam Qbq Qeq QcZ Qh1 Qa7 QU QJ QbA QxF QuE.
Open Scope N_scope.
Lemma YjR5 {F}(s t:state 64 F)key f args ev cost:
Yrh f=Some cost ->mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yw5 s t key f args ->forall off,off=8 \/off=232 ->Yj t ev off=Yj s ev off.
Proof.
intros Check M Fm Ev(vs & b & ls & sh & rv & z & Args & Look & Run & ->)off Field.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Yrh in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *;destruct(Yj en ev 16)as[sp]eqn:S.
assert(R:eval en(Yf3 16)=Some(ValWord sp))by(apply(YeC en ev 16 sp Ev);[apply(Yca en ev 16 M Fm);lia|exact S]).
destruct(YDF en z ev sp rv Ev R Run)as(_ & _ & Other).
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply(Other(ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !QZ.Yq in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ywr(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(_ & Mem).
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem(ev+n2w off)%w);left;destruct Field as[->| ->];rewrite YvO by lia;lia.
Qed.
Theorem YlVB {F} fuel p root(start s t:state 64 F)ev prev older ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->YG ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YahW s ev ->Yb5W s ev prev older ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YahW u ev /\Yb5W u ev prev older /\Ybh u ev 16+n=Ybh s ev 16 /\Ybh u ev 232=Ybh s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Bank Site E.
Ltac unchanged_bank_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[assumption|split;lia]]]]]].
- unchanged_bank_scan Scan s t.
- destruct p;try solve[unchanged_bank_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn[scan_message_operands]in Scan;destruct(Yrh f)as[cost|]eqn:Price;[|unchanged_bank_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yw5 s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(YctN s mid _ f _ ev cost Price M Fm Ev Stack Bind)as(Em & Valid & H & Cap).
assert(Mid:mapped mid)by exact(YP _ _ _ _ Call M).
assert(Bm:Yb5W mid ev prev older).
{ destruct Bank as(base & sp & cap & B & _ & C & Geo).
exists base,(YbG8(memory mid)ev 16),cap;split;[|split;[apply YeuA|split;[|exact Geo]]].
all:rewrite(YjR5 s mid _ f _ ev cost Price M Fm Ev Bind)by auto;assumption. }
destruct(IH rest mid last q consumed Next Mid Fm Em Valid Bm At Body)as(u & finish & Path & R & Mem & Eu & Vu & Bu & Count & Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;[exact Bu|split;lia]]]]]].
Qed.
End Qb1S.

Module QacB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTa QkZ Qaf QaM Qbu QbV Qah Qce QfI Qag QN QT QJ Qgx Qbw Qgk QZ Qap QaX QY QuE QbA.
Open Scope N_scope.
Import Qam QG2 Qay QaH QU Qj3 Qb1S Qvf QxF Qbh Qjb QeK QXc Qy7 Qax Qbi Qao QbU QaY ProtectedGlobal Qa2 Qbw Qmo Qks QhY Qat Qci.
Import asm.
Import panLang.
Import QRT Qao Qak QXc.
Definition Y5t:=Yh guestFn_extend_memory_cost2.
Definition YiaV:=Eval vm_compute in grow_preparation 12[strlit "extend_memory_cost1"].
Definition YbWG:=Ydv YiaV.
Definition YdoB(a e:exp 64):=match a with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "ev")&&bool_decide(w=n2w 32)|_=>false end.
Lemma YiaW a e:YdoB a e=true ->a=Yfl(strlit "ev")32.
Proof. intro Q;unfold YdoB in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K,W;subst;reflexivity. Qed.
Example cost_readers_closed:forallb(YaE YY2 YbWG)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_cost_shape:
YbXS YdoB(fun _ _=>false)YbWG Y5t=true /\
scalar_store_scope YY2 YbWG FEMPTY Y5t=true /\
keeps_key(strlit "ev")Yme Y5t=true.
Proof. vm_compute;auto. Qed.
End QacB.

Module QjR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTa QkZ Qaf QaM Qbu QbV Qah Qce QfI Qag QN QT QJ Qgx Qbw Qgk QZ Qap QaX QY QuE QbA.
Open Scope N_scope.
Definition YnY op:=fst(YdGH op).
Definition Yn0 op:=YdN(YnY op).
Import QacB Qaa Qa8 Qbl QQ Qam QG2 Qay QaH QU Qj3 Qb1S Qvf QxF Qbh Qjb QeK QXc Qy7 Qax Qbi Qao QbU QaY ProtectedGlobal Qa2 Qbw Qmo Qks QhY Qat Qci.
Definition YhZ:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of";"extend_memory"].
Definition YdWV:=Eval vm_compute in grow_preparation 12(List.map strlit["is_warm_address";"add_sat";"sat_word";"calculate_message_call_gas"]).
Definition YGO:=Ydv YdWV.
Definition Yk9K f:=YGO f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2")||Ydv YhZ f.
Definition YlVC op:=
YbXS(YuS[72;184])(fun _ _=>false)Yk9K(Yn0 op) &&
keeps_key(strlit "ev")Yme(Yn0 op) &&YoO(Yn0 op).


Example setup_reads_only:forallb(YaE YY2 YGO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QjR.

Module QfT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qax Qjb QfU QjR QN QT QJ QbU Qaf Qak QU QhG Qao.
Open Scope N_scope.

Inductive account_table_field:=block_reads | Ysz | transaction_code | warm_addresses.
Definition YT0 field:=match field with
|block_reads=>(strlit "bs",72,strlit "addr")
|Ysz=>(strlit "ts",8,strlit "addr")
|transaction_code=>(strlit "ts",40,strlit "k")
|warm_addresses=>(strlit "ev",168,strlit "addr")end.
Definition Ynp field:list(exp 64):=let '(owner,offset,key):=YT0 field in
[Ya7 owner offset;Var Local key;Const(n2w 1)].
Definition Y8b field(args:list(exp 64)):=let '(owner,offset,key):=YT0 field in
match args with
|[panLang.Load One(Op Add[Var Global g;Const i]);Var Local k;Const v] =>
bool_decide(g=owner)&&bool_decide(i=n2w offset)&&bool_decide(k=key)&&bool_decide(v=n2w 1)
|_=>false end.
Definition Yfdi args:=existsb(fun f=>Y8b f args)[block_reads;Ysz;transaction_code;warm_addresses].
Lemma YaPn field args:Y8b field args=true ->args=Ynp field.
Proof.
unfold Y8b,Ynp;destruct(YT0 field)as[[owner off]key].
intro Good;solve_mark_match Good;rewrite !Bool.andb_true_iff in Good;destruct Good as(((A & B) & C) & D);
apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition YfgG(p:prog 64):=match p with
| Call _ f args | DecCall _ _ f args _ =>bool_decide(f=strlit "htab_set") && negb(Yfdi args)
| _=>false end.






Example prepare_table_syntax:
forallb(YaE YfgG YnV)(functions guestAst)=true /\
excludes_site YfgG YnV YaF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yi7v p args:YfgG p=false ->YJ p(strlit "htab_set")args ->
exists field,args=Ynp field.
Proof.
intros Check Here;destruct p;cbn[YJ]in Here;try contradiction;
destruct Here as[-> ->];change(negb(Yfdi args)=false)in Check;
apply Bool.negb_false_iff in Check;unfold Yfdi in Check;
apply existsb_exists in Check as(field & _ & Same);exists field;exact(YaPn _ _ Same).
Qed.


Theorem YgFJ {F}(s u:state 64 F)p args:
code s=Yi ->reached YaF s p u ->
YJ p(strlit "htab_set")args ->exists field,args=Ynp field.
Proof.
intros Code At Call;apply(Yi7v p args);[|exact Call].
exact(YaT _ _(proj1 prepare_table_syntax)_ _ _ _ Code(proj2 prepare_table_syntax)At).
Qed.
End QfT.

Module QcT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT Qak Qdu QdW QY QN QU QJ QT Q33 Qid.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition YDl {F}(en:state 64 F)field holder tab key:=
let '(global,offset,_) :=YT0 field in
FLOOKUP(globals en)global=Some(ValWord holder) /\
memaddrs en(holder+n2w offset)%w /\Yj en holder offset=panSem.Word tab /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")(n2w 1).

Lemma Ybai {F}(s:state 64 F)global off v:
eval s(Ya7 global off)=Some v ->
exists h tab,FLOOKUP(globals s)global=Some(ValWord h) /\memaddrs s(h+n2w off)%w /\Yj s h off=panSem.Word tab /\v=ValWord tab.
Proof.
intro Read.
assert(H:exists h,FLOOKUP(globals s)global=Some(ValWord h)).
{ unfold Ya7,Yfl in Read;cbn[eval extra.OPT_MMAP]in Read;
destruct(FLOOKUP(globals s)global)as[[[h]| | ]|]eqn:G;try discriminate Read;eexists;reflexivity. }
destruct H as(h & G);pose proof(Ydy s global h off G)as Addr.
destruct(classical_dec(memaddrs s(h+n2w off)%w))as[Accessible|Out].
2:{ unfold Ya7 in Read;rewrite(Ya44 s _ _ Addr Out)in Read;discriminate. }
destruct(memory s(h+n2w off)%w)as[tab]eqn:T.
pose proof(YNt s _ _ _ Addr Accessible T)as V.
change(eval s(Ya7 global off)=Some(ValWord tab))in V;rewrite Read in V;injection V as ->.
exists h,tab;auto 8.
Qed.

Theorem YA0 {F}(s:state 64 F)field b ls rt:
code s=Yi ->QJ.entry_call s(strlit "htab_set")(Ynp field)b ls rt ->
b=Yh guestFn_htab_set /\exists holder tab key,YDl(set_locals ls(dec_clock s))field holder tab key /\
let '(_,_,name):=YT0 field in Ya s name key.
Proof.
intros Code(vs & Args & Look & _).
unfold Ynp in Args;unfold YDl;destruct(YT0 field)as[[g off]name].
change(extra.OPT_MMAP(eval s)[Ya7 g off;Var Local name;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ya7 g off))as[v|]eqn:V;[|discriminate Args].
destruct(Ybai s g off v V)as(h & tab & G & Dom & Cell & ->).
change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args.
destruct(FLOOKUP(locals s)name)as[key|]eqn:K;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite Code,Fn in Look.
destruct(_ && _)%bool eqn:Check in Look;[|discriminate Look].
injection Look as <- <- <-.
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? ? ? ? T More];subst;inversion More as[|? ? ? ? KeyType Tail];subst.
destruct key as[[key]| |];try discriminate KeyType.
split;[reflexivity|exists h,tab,key;repeat split;assumption ||reflexivity].
Qed.
End QcT.

Module Qtl.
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
Import QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.

Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN.
Import QcT QfT Qpn QfJ Qdk Qfu QkX Qad Qc9 QpO QBA Qax QVI Qjb QJ Qdu Qag QbU QaV Qbw Qaa.
Import Parameters.
Definition Yg5j(p:prog 64):=match p with panLang.Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Definition Yk88:=Eval vm_compute in grow_preparation 12[strlit "htab_set"].
Definition setter_member f:=existsb(fun g=>bool_decide(f=g))Yk88.
Example setter_exception_check:forallb(YaE Yg5j setter_member)(functions guestAst)=true /\
excludes_site Yg5j setter_member(Yh guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yayr {F}(s t:state 64 F)r:code s=Yi ->
evaluate(Yh guestFn_htab_set,s)=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Run Fin;destruct r as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Fin;subst tag.
destruct(YamM(strlit "EvmErr")err _ _ Run)as(label & e & u & At & -> & _).
pose proof(YaT _ _(proj1 setter_exception_check)_ _ _ _ C(proj2 setter_exception_check)At)as Bad;discriminate Bad.
Qed.
End Qtl.

Module QvL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Definition decode_args:list(exp 64):=[RField 1(Var Local(strlit "leaf"));RField 2(Var Local(strlit "leaf"));Var Local(strlit "a")].
Definition Yvd:=Call(Some(None,None))(strlit "decode_account_from_leaf")decode_args.
Definition YGl(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_account_from_leaf")|_=>false end.
Definition decode_tail:prog 64:=panLang.Return(Var Local(strlit "a")).
Definition YbdD:=Seq Yvd decode_tail.
Definition YbFi:=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]YbdD.
Definition Ybqc(p:prog 64):=match p with Seq a _=>YGl a|_=>false end.
Definition YbXk(p:prog 64):=match p with DecCall _ _ _ _ b=>Ybqc b|_=>false end.
Example decode_sources:Ypz YGl YbdD /\Ypz Ybqc YbFi.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example decode_alloc_sources:forallb(YaE YbXk writer_family)(functions guestAst)=true /\
forallb(YaE YbXk Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque decode_tail.
Lemma Yhug {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yvd s ->exists dst,Ya s(strlit "a")dst /\w2n dst+56<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yks _ _ _ _ _(proj1 decode_sources)C At eq_refl)as(mid & Visit & Edge).
change(child_run(Seq Yvd decode_tail)mid Yvd s)in Edge;inversion Edge;subst.
destruct(Yks _ _ _ _ _(proj2 decode_sources)C Visit eq_refl)as(en & Alloc & Step).
pose proof(YAX YbXk(proj1 decode_alloc_sources) (proj2 decode_alloc_sources)
eq_refl eq_refl eq_refl start en YbFi M Base eq_refl Alloc)as(hp & Pointer & Lo & Hi & Align).
unfold YbFi in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(YN _ _ C _ _ Alloc),Yet in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 56)v(YN _ _ C _ _ Alloc)eq_refl H)as(dst & Old & Space & End & -> & _)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 56:word 64))with 56 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.

Theorem Ykr9 {F}(start s:state 64 F)p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter.
assert(Mark:YGl p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)At Mark)as ->.
destruct(Yhug start s M Base At)as(dst & A & End).
cbn[YJ]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YN _ _(proj1 M)_ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|exact End].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
End QvL.

Module Qzm.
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
Import alignment.
Import QbU Qbw QnG QJ Qbi.
Import Qagq.
Import Qbta QaP.
Definition YfkX byte k:prog 64:=if byte:bool then StoreByte(YaNd k) (Const(n2w 0))else Store(YaNd k) (Const(n2w 0)).
Inductive zero_block(d:N):prog 64->Prop:=
| zero_advance:zero_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
| Ya1A byte k tail:k<d -> zero_block d tail -> zero_block d(Seq(YfkX byte k)tail).
Ltac check_zero_block:=first[apply zero_advance|
lazymatch goal with |-zero_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(Ya1A _ true k)
| |-zero_block _(Seq(StoreByte _ _)_)=>apply(Ya1A _ true 0)
| |-zero_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(Ya1A _ false k)
| |-zero_block _(Seq(Store _ _)_)=>apply(Ya1A _ false 0)end;[lia|check_zero_block]].
Theorem Ykt2 {F} d p:zero_block d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> w2n dst+size<=w2n addr ->YKq addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply YYE;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YbcY s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y4m.
+ apply YYE;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[YfkX YcaZ].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
injection Read as <-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YDQ _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybi _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.

Definition YbDa {F} dst size addr p:=
(forall s t:state 64 F,Y2Y s dst size ->evaluate(p,s)=(None,t) ->Y2Y t dst size) /\
(forall s:state 64 F,Y2Y s dst size ->YKq addr p s).
Import QdB.
Lemma YhsW {F} d p:zero_block d p ->store_body p=true ->@Ya5E F(strlit "dst")p.
Proof.
induction 1;intro Ordinary.
- apply Ybl;reflexivity.
- intros s t r E Flow;pose proof(Yapp _ s Ordinary)as Done;rewrite E in Done.
destruct r as[[| | | | | | ]|];try contradiction.
destruct(Ya3 _ _ _ _ E)as(u & Put & Tail).
assert(L:locals u=locals s)by(destruct byte;[exact(YaEA _ _ _ _ Put)|exact(proj1(Ybi _ _ _ _ Put))]).
rewrite <-(L);apply(IHzero_block ltac:(destruct byte;exact Ordinary)u t None Tail Logic.I).
Qed.
Lemma Yd6E {F} dst size addr full d p:
zero_block d p ->YaAi(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@YbDa F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t(x & Bound & Cur & D)E.
pose proof(YcLm(strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur)as End.
rewrite E in End;exists(YzR x size d);split;[apply YaM0,Bound|split;[exact(proj2 End eq_refl)|]].
unfold Ya;rewrite(YbA9 _ _ _(YhsW d p Shape Ordinary)s t None E Logic.I);exact D. }
intros s(x & Bound & Cur & D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(YXf s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(Ykt2 d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Yapp p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[Yuo]in NI;rewrite word_add_n2w in NI.
pose proof(Yor _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[Yuo]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yor _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[Yuo]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.

Lemma YfwW {F} dst size addr p q:@YbDa F dst size addr p ->
@YbDa F dst size addr q ->@YbDa F dst size addr(Seq p q).
Proof.
intros(L & A)(R & B);split.
- intros s t C E;destruct(Ya3 _ _ _ _ E)as(u & U & T);exact(R u t(L s u C U)T).
- intros s C;apply Y4m;[exact(A s C)|intros u U;exact(B u(L s u C U))].
Qed.
Lemma YfwQ {F} dst size addr g p:@YbDa F dst size addr p ->@YbDa F dst size addr(If g p Skip).
Proof.
intros(L & A);split.
- intros s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(L s t C E)|rewrite evaluate_eqn in E;injection E as <-;exact C].
- intros s C;apply Yc7G;[exact(A s C)|apply YYE;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma YcgU {F} dst size addr p q:@YbDa F dst size addr p ->
(forall s:state 64 F,Y2Y s dst size ->YKq addr q s) ->
forall s:state 64 F,Y2Y s dst size ->YKq addr(Seq p q)s.
Proof. intros(L & A)R s Cur;apply Y4m;[exact(A s Cur)|intros u E;exact(R u(L s u Cur E))]. Qed.
Theorem YaW7 {F}(s:state 64 F)dst size addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->YeI(Yh guestFn_memzero)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64)by(pose proof(w2n_lt addr);lia).
apply Y9C;intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y2b(strlit "i")(strlit "n")zero_parts)in Edge end.
unfold Y2b in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
assert(C:Y2Y en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y2Y st dst size ->YKq addr cmd st)by exact(Safe en C q t More)end.
apply(YcgU dst size addr).
2:{ apply YcgU;[|apply YcgU;[|intros st _;apply YYE;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(Yd6E dst size addr true 8)|apply(Yd6E dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y1U guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply YfwQ,YfwW.
all:first[apply(Yd6E dst size addr true 32)|apply(Yd6E dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y1U guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qzm.

Module Qww.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Definition YIe:=strlit "acct_out".
Definition decoder_body:=Yh guestFn_decode_account_from_leaf.
Definition YaE8(offset:N):exp 64:=Op Add[Var Local YIe;Const(n2w offset)].
Definition Ydnk:=[YaE8 8;Const(n2w 32)].
Definition YaAk:prog 64:=Call(Some(None,None))(strlit "memzero")Ydnk.
Definition Yba2(p:prog 64):=match p with
|Store(Op Add[Var Local k;Const _])_=>bool_decide(k=YIe)
|Call _ f[Op Add[Var Local k;Const _];Const _]=>bool_decide(k=YIe)&&bool_decide(f=strlit "memzero")
|_=>false end.
Definition Yiml:=Eval vm_compute in grow_preparation 12(source_callees decoder_body).
Definition Y23 f:=existsb(fun g=>bool_decide(f=g))Yiml.
Example decode_output_sites:forallb(YaE Yba2 Y23)(functions guestAst)=true /\
local_path_check YIe Y23 account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YauR:=YbVE 20(strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")].
Example caught_excludes_output:excludes_site Yba2 Y23 YauR=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque account_tail Yi.
Lemma YjOA {F}(s u:state 64 F):code s=Yi -> evaluate(YauR,s)=(None,u) ->
FLOOKUP(locals u)YIe=FLOOKUP(locals s)YIe.
Proof.
intros C E;unfold YauR,YbVE in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;unfold YIe;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
exfalso;eapply Y8e;[|exact E|exact Logic.I];exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
Qed.
Lemma YdrE {F} name sh e body(s u:state 64 F)q:
reached(Dec name sh e body)s q u ->Yba2 q=true ->
exists v,reached body(set_var name v s)q u.
Proof.
intros At Mark;destruct(Ya5 _ _ _ _ At)as[(<- & _)|(p & en & Edge & More)];[discriminate|].
inversion Edge;subst;eauto.
Qed.
Theorem YemX {F}(s u:state 64 F)q:
code s=Yi ->reached decoder_body s q u ->Yba2 q=true ->
FLOOKUP(locals u)YIe=FLOOKUP(locals s)YIe.
Proof.
intros C At Mark;unfold decoder_body in At.
destruct(YdrE _ _ _ _ _ _ _ At Mark)as(it & A).
destruct(YdrE _ _ _ _ _ _ _ A Mark)as(e & B).
set(en:=set_var(strlit "e")e(set_var(strlit "it")it s))in *.
change(reached(Seq YauR account_tail)en q u)in B.
destruct(Ya5 _ _ _ _ B)as[(<- & _)|(p & z & Edge & More)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 decode_output_sites)_ en _ _ C caught_excludes_output More);congruence.
- lazymatch goal with E:evaluate(_,_)=_ |- _=>rename E into Prefix end.
rewrite(YaAe _ _ _ account_tail z(proj1 decode_output_sites) (eq_trans(evaluate_code_invariant _ _ _ _ Prefix)C)
(proj2 decode_output_sites)_ _ More Mark),(YjOA en z C Prefix).
unfold en,YIe;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qww.

Module QavI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Import QtS Qj6 Qjq QAU.
Lemma YhFH {F} f args dst catch key h:
(catch=strlit "EvmErr" \/@Y7o F f) ->@YCz F h ->
@YCz F(panLang.Call(Some(dst,Some(catch,(key,h))))f args).
Proof.
intros Allowed Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct dst as[[vk name]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- destruct(bool_decide(tag=catch))eqn:Tag in E.
+ destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exact(Safe(set_var key exn(set_locals(locals s)z))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
+ injection E as -> -> _;destruct Allowed as[->|Fn];[discriminate Tag|rewrite C in L;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B)].
Qed.
Fixpoint caught_error_free(allow:mlstring->bool)(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>caught_error_free allow a && caught_error_free allow b
|Dec _ _ _ b|While _ b=>caught_error_free allow b
|DecCall _ _ f _ b=>allow f && caught_error_free allow b
|panLang.Call(Some(_,Some(tag,(_,h))))f _=>(bool_decide(tag=strlit "EvmErr") || allow f) && caught_error_free allow h
|_=>evm_error_free allow p end.
Lemma YfA3 {F} allow:(forall f,allow f=true ->@Y7o F f) ->
forall p,caught_error_free allow p=true ->@YCz F p.
Proof.
intros Env;fix IH 1;intro p;destruct p;intro Q;try solve[exact(Yzt allow Env _ Q)].
all:cbn[caught_error_free]in Q.
all:try solve[apply YcH5,IH,Q|apply Yebz,IH,Q].
all:try solve[apply andb_true_iff in Q as[A B];apply YebA;apply IH;assumption|apply andb_true_iff in Q as[A B];apply YcH4;apply IH;assumption|apply andb_true_iff in Q as[A B];apply Yeby;[apply Env,A|apply IH,B]].
destruct o as[[dst[[tag[key h]]|]]|];try solve[apply(Yzt allow Env);exact Q].
apply andb_true_iff in Q as[Either Body];apply YhFH.
- apply orb_true_iff in Either as[T|A];[left;exact(proj1(bool_decide_spec _)T)|right;exact(Env _ A)].
- exact(IH h Body).
Qed.
Fixpoint safe_caught_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yi name with Some(_,(p,_))=>caught_error_free(safe_caught_callee k)p|None=>false end end.
Lemma Yb9W {F} k f:safe_caught_callee k f=true ->@Y7o F f.
Proof.
revert f;induction k as[|k IH];intros f Q;[discriminate Q|].
cbn[safe_caught_callee]in Q;intros vs p ls rt L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:Fn;[|discriminate Q].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L];exact(YfA3 _(fun f=>IH f)b Q).
Qed.
End QavI.

Module QbM4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QaL QsL QaK0 Qav QJW Q9L QhD Qc7 QaV Qj6 QtS Qpp QavI Qbv Qaw.
Definition YbXr:=List.map strlit["rlp_decode_fully";"rlp_item";"rlp_list_to_slices"].
Example decoder_rlp_errors:forallb(safe_caught_callee 15)YbXr=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YemZ {F}(s t:state 64 F)f args b ls sh r hp fp sp:
List.In f YbXr ->mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
exists next,YaL t next fp sp /\YbK next fp sp /\Yuy s t(w2n sp).
Proof.
intros In M Ptr Ord(vs & Args & L & Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(Yb9W 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QsL.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaOc vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & _ & Hi);exists hp;auto.
- destruct(YXO vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & _ & Hi);exists hp;auto.
- assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qam.Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YazW en t hp fp sp v M Ptr Ord Run)as(count & _ & _ & _ & P & O & _ & Hi);eexists;exact(conj P(conj O Hi)).
Qed.
End QbM4.

Module Qcp5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qzm Qagq.
Import Qww QbM4 QsL QavI QtS Qj6 Qpp QaV Qbr QaL Qaw QpH Qbv.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma YcP3 {F}(s t:state 64 F)args r:code s=Yi ->
evaluate(Call(Some(None,None))(strlit "mpt_fail")args,s)=(r,t) ->YaU r ->False.
Proof.
intros C E Flow;destruct r as[[| | | |v|tag ex|evt]|];try contradiction;
try solve[exact(Y8e _ _ _ _ C E Logic.I)].
change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YcfY _ args None(Yb9W 4 _ mpt_fail_safe)s t ex C E).
Qed.
Lemma YhXE {F}(s t:state 64 F)hp fp sp r:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YauR,s)=(r,t) ->YaU r ->
exists next,YaL t next fp sp /\YbK next fp sp /\QJW.Yuy s t(w2n sp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YauR,YbVE in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
exact(YemZ s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord
(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply YcP3;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(Yb9W 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End Qcp5.

Module QajP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qww Qzm Qagq.
Example decoder_code:FLOOKUP Yi(strlit "decode_account_from_leaf")=
Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdAP {F}(start s u:state 64 F)p args b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->Yba2 q=true ->
exists dst,Ya u YIe dst /\w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ykr9 start s p args b ls rt M Base At Here Enter)as(dst & Ptr & Fit).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
exists dst;split;[unfold Ya;rewrite(YemX(set_locals ls(dec_clock s))u q C Visit Mark);exact Ptr|exact Fit].
Qed.
Lemma YcGn {F}(s:state 64 F)dst off:
Ya s YIe dst -> eval s(YaE8 off)=Some(ValWord(dst+n2w off)%w).
Proof.
intro Ptr;unfold YaE8;cbn[eval extra.OPT_MMAP];rewrite Ptr.
change(Some(ValWord(dst+(n2w off+n2w 0))%w)=Some(ValWord(dst+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Local Opaque Yi Yh.
Theorem YfMU {F}(start s u:state 64 F)p args b ls rt body loc sh addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))YaAk u ->
QJ.entry_call u(strlit "memzero")Ydnk body loc sh ->
scratchStart<=w2n addr ->YeI body(set_locals loc(dec_clock u))addr.
Proof.
intros M Base At Here Enter Visit Clear Floor.
destruct(YdAP _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(dst & Ptr & Fit).
destruct Clear as(vs & Args & Look & Tick).
cbn[Ydnk extra.OPT_MMAP]in Args;rewrite(YcGn u dst 8 Ptr)in Args;injection Args as <-.
assert(C:code u=Yi)by exact(YN b(set_locals ls(dec_clock s)) (YN _ _(proj1 M)_ _ At)_ _ Visit).
rewrite C in Look.
unfold lookup_code in Look.
rewrite YX1 in Look.
lazymatch type of Look with(if ?guard then _ else _)=_=>destruct guard eqn:Ok end;[|discriminate Look].
injection Look as Program Locals Shape.
subst body loc sh.
apply(YaW7 _(dst+n2w 8)%w 32 addr);try reflexivity.
rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
Theorem YfM4 {F}(start s u:state 64 F)p args b ls rt off e addr dst(v:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(YaE8 off)e)u ->
off+8<=56 ->scratchStart<=w2n addr ->eval u(YaE8 off)=Some(ValWord dst) ->
misses_words addr dst(flatten(ValWord v)).
Proof.
intros M Base At Here Enter Visit Small Floor Read.
destruct(YdAP _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(out & Ptr & Fit).
rewrite(YcGn u out off Ptr)in Read;injection Read as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
End QajP.

Module Qau7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qww Qzm Qagq.
Import QbM4 Qcp5 QajP Qd1 Qcv Qab QN5 QaV Qbv Qbr QnH QhN Qbe Qag Qaw.
Import panLang.
Definition Yes4:list N:=[0;40;48].
Definition YckG(a e:exp 64):=
existsb(fun i=>bool_decide(a=YaE8 i))Yes4 ||
(bool_decide(a=Var Local(strlit "lp")) && Ybyz e).
Definition YcNH(p:prog 64):=Yk6 p ||match p with
|Store a e=>YckG a e
|Call(Some(None,None))f _=>bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YaAk)
|Call(Some(_,Some _))_ _=>bool_decide(p=YauR)
|_=>false end.
Definition YbXq f:=existsb(fun g=>bool_decide(f=g))YbXr.
Example decoder_plan:YeM YcNH YbXq decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.


Definition YbXp {F}(en:state 64 F):=
(forall i e u v,List.In i Yes4 ->reached decoder_body en(Store(YaE8 i)e)u ->
eval u e=Some v ->exists w,v=ValWord w) /\
(forall e u dst,reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart).
Lemma field_fits i:List.In i Yes4 ->i+8<=56.
Proof. intros[<-|[<-|[<-|[]]]];lia. Qed.
Import Qne QJW.
Definition YbdF {F}(u:state 64 F)(addr:word 64):=
exists hp fp sp,YaL u hp fp sp /\ YbK hp fp sp /\ w2n sp<=w2n addr.
Lemma Yem0 {F}(u z:state 64 F)addr: globals z=globals u ->
YbdF u addr ->YbdF z addr.
Proof.
intros G(hp & fp & sp & Ptr & Ord & Hi);exists hp,fp,sp;split;[|auto].
unfold YaL in *;rewrite G;exact Ptr.
Qed.


Theorem YckE {F}(start s t:state 64 F)p args b ls rt r addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
let en:=set_locals ls(dec_clock s)in scratchStart<=w2n addr ->
YbdF en addr ->YbXp en ->
evaluate(b,en)=(r,t) ->Yaf r -> memory t addr=memory s addr.
Proof.
intros M Base At Here Enter en Floor Arenas(Fields & Lane)Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>YbdF u addr /\ Yl7 addr(memory s addr)u).
assert(Same:forall u z,Yx z=Yx u ->P u ->P z).
{ intros u z E(Room & Cell);split.
- exact(Yem0 u z addr(f_equal snd E)Room).
- exact(Yws addr(memory s addr)u z E Cell). }
assert(Caught:YdX decoder_body en P YauR).
{ intros u o z Visit Prior E Good.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi)Cell].
destruct(YhXE u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next & Pz & Oz & Keep).
split;[exists next,fp,sp;auto|unfold Yl7 in *;rewrite(Keep addr Hi);exact Cell]. }
assert(Keep:YdX decoder_body en P decoder_body).
{ refine(YxF decoder_body en P Same YcNH YbXq _ _ decoder_body decoder_plan).
- intros q Check;unfold YcNH in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(Ydf _(@YgZ F)_ Pure _ _ _(YN _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+ intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YckG in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i & In & Eq);apply bool_decide_spec in Eq;subst e.
destruct(Fields _ _ _ _ In Visit V)as(w & ->);exact(YfM4 _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i In)Floor D).
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(YbyA e0 u val Scalar V)as(w & ->);split;[|exact Logic.I];intro Eq;subst dst;pose proof(Lane _ _ _ Visit D);lia. }
unfold P,Yl7 in *;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as <- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as <- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YBi _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+ destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
* apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcP3 u z _ o(YN _ en C _ _ Visit)E Good).
* apply bool_decide_spec in Clear;rewrite Clear.
refine(YaYm _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E _;pose proof(YN _ en C _ _ Visit)as Cu.
pose proof(YfMU _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit Call Floor)as W.
split.
{ pose proof Call as(vs' & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu YX1 L)as ->.
exact(Yem0 u z addr(YaW6(set_locals loc(dec_clock u))z o Cu E) (proj1 Prior)). }
unfold Yl7;rewrite(YgH body(set_locals loc(dec_clock u))addr Cu W(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Call)o z E);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YbXq in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi)Cell].
destruct(YemZ u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next & Pz & Oz & Keep).
split;[exists next,fp,sp;auto|unfold Yl7 in *;rewrite(Keep addr Hi);exact Cell]. }
assert(G:YaU r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Flow ||contradiction).
exact(proj2(Keep en r t(reached_root _ _) (conj Arenas eq_refl)Run G)).
Qed.
End Qau7.

Module Qdjg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbi Qbz.
Import Qoe QU QbD.
Open Scope N_scope.
Import QasH.
Import Qww QvL Qjb QDr.
Import words.
Import panProps.
Open Scope N_scope.
Definition YcrB(p:prog 64):=match p with
|Store a(Var Global _)=>false
|Store a e=>Yba2 p
|_=>false end.
Definition YeGv known e:=YcEw known e ||match e with
|RField i(Var Local k)=>bool_decide(i=1) &&match FLOOKUP known k with Some(Comb[One;One;One;One])=>true|_=>false end
|_=>false end.
Lemma Yjwm {F} known e(s:state 64 F)v:YaO5 known s ->
YeGv known e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env Q V;unfold YeGv in Q;apply orb_true_iff in Q as[Scalar|Field];[exact(Ycdc _ _ _ _ Env Scalar V)|].
destruct e;try discriminate Field;destruct e;try discriminate Field;destruct v0;try discriminate Field.
apply andb_true_iff in Field as[Index Kind];apply bool_decide_spec in Index;subst n.
destruct(FLOOKUP known m)as[sh|]eqn:T;try discriminate Kind.
destruct sh as[|xs|];try discriminate Kind;do 4(destruct xs as[|a xs];[discriminate Kind|destruct a;try discriminate Kind]);destruct xs;try discriminate Kind.
specialize(Env _ _ T);unfold YH3 in Env;destruct(FLOOKUP(locals s)m)as[w|]eqn:At;try discriminate.
injection Env as Shape;destruct w as[w|xs|nm fs];try discriminate Shape.
destruct xs as[|a[|b[|c[|d[|h tl]]]]];try discriminate Shape.
cbn[shape_of list.MAP]in Shape;injection Shape as A B C D.
cbn[eval]in V;rewrite At in V;injection V as <-;apply Ye4,B.
Qed.
Section Fields.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaE mark allow)(functions guestAst)=true.
Fixpoint local_field_scope(known:YbtS)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a && local_field_scope known a && local_field_scope known b
|If _ a b=>local_field_scope known a && local_field_scope known b
|Dec k sh _ b=>local_field_scope(known |+ (k,sh))b
|DecCall k sh f _ b=>allow f && local_field_scope(known |+ (k,sh))b
|Store a e=>negb(mark p) || YeGv known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem Yjwn {F} p:forall known,local_field_scope known p=true ->forall(s t:state 64 F)a e,
code s=Yi ->YaO5 known s ->reached p s(Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Q At);congruence];
destruct(Ya5 _ _ _ _ At)as[(Eq & ->)|(a & u & Step & More)];try discriminate Eq;
cbn[local_field_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Ye5;eassumption|apply(YbJh _ st st);[exact Keys|reflexivity || (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(Yjwm _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape & L) & R);inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|eapply Ye5;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L & R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed & Ok);inversion Step;subst.
+ match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _(Ye5 _ _ _ _ C Step)Safe More);congruence.
+ eapply IHp;[exact Ok|eapply Ye5;eassumption|eapply YbJh;[exact Keys|reflexivity || assumption]|exact More|exact W].
Qed.
End Fields.

Example local_field_plan:forallb(YaE YcrB Y23)(functions guestAst)=true /\
local_field_scope YcrB Y23 FEMPTY account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yks0 {F}(en u:state 64 F)a e v:
code en=Yi ->reached decoder_body en(Store a e)u ->
YcrB(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C Visit Mark V;assert(Output:Yba2(Store a e)=true).
{ unfold YcrB in Mark;destruct e;try exact Mark;destruct v0;exact Mark || discriminate Mark. }
destruct(YdrE _ _ _ _ _ _ _ Visit Output)as(it & A).
destruct(YdrE _ _ _ _ _ _ _ A Output)as(err & B).
set(st:=set_var(strlit "e")err(set_var(strlit "it")it en))in *.
change(reached(Seq YauR account_tail)st(Store a e)u)in B.
destruct(Ya5 _ _ _ _ B)as[(Bad & _)|(p & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 decode_output_sites)_ st _ _ C caught_excludes_output More);congruence.
- eapply(Yjwn YcrB Y23(proj1 local_field_plan)account_tail FEMPTY(proj2 local_field_plan)z u a e).
+ eapply eq_trans;[eapply evaluate_code_invariant;eassumption|exact C].
+ intros k sh Bad;discriminate Bad.
+ exact More.
+ exact Mark.
+ exact V.
Qed.
End Qdjg.

Module Qs1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qww Qzm Qagq.
Import Qdjg QajP QbK.
Import SourceSemantics.
Definition YyV:=List.map strlit["empty_trie_root";"empty_code_hash"].
Definition Ygwg(p:prog 64):=match p with Store a(Var Global k)=>
Yba2 p && negb(existsb(fun g=>bool_decide(k=g))YyV)
|_=>false end.
Example decoder_field_globals:forallb(YaE Ygwg Y23)(functions guestAst)=true /\
excludes_site Ygwg Y23 decoder_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YiJP a e:Yba2(Store a e)=true ->
YcrB(Store a e)=true \/exists key,e=Var Global key.
Proof. intros H;destruct e;try(left;exact H);destruct v;[left;exact H|right;eauto]. Qed.
Lemma YZB input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
forall key,List.In key YyV ->Yhq(set_clock k s0)key.
Proof.
intros D key In;change(Yhq s0 key);eapply(YZA key guestAst _ s0 false);
[discriminate|exact D|destruct In as[<-|[<-|[]]];vm_compute;reflexivity].
Qed.
Theorem YbIn {F}(start s u:state 64 F)p xs b ls rt off e val:
code start=Yi ->(forall key,List.In key YyV ->Yhq start key) ->
reached QG.entry_call start p s ->YJ p(strlit "decode_account_from_leaf")xs ->
QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(YaE8 off)e)u ->
eval u e=Some val ->exists w,val=ValWord w.
Proof.
intros C Constants At Here Enter Visit Read;pose proof(YN _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YiJP(YaE8 off)e eq_refl)as[Local|(key & ->)].
- exact(Yks0 en u _ _ _ Cs Visit Local Read).
- pose proof(YaT _ _(proj1 decoder_field_globals)decoder_body en _ _ Cs(proj2 decoder_field_globals)Visit)as K.
change(negb(existsb(fun g=>bool_decide(key=g))YyV)=false)in K.
apply Bool.negb_false_iff,existsb_exists in K as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
assert(Body:reached QG.entry_call start decoder_body en).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(Yqg _ _ _ _ key(Yn _ _ _ _ _ _ Body Visit)(Constants key In))as(w & W).
change(FLOOKUP(globals u)key=Some val)in Read;rewrite W in Read;injection Read as <-;eauto.
Qed.
End Qs1.

Module Qas6.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qww.
Import Qaop Qau7 Qs1 QajP.
Definition Yinq {F}(en:state 64 F):=forall e u dst,
reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart.


Definition Yhut {F}(en:state 64 F)addr initial:=forall p f args,List.In f YbBI ->YJ p f args ->
YcC YaF en(Yl7 addr initial)p f args.
End Qas6.

Module Qa9i.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qzm Qagq.
Import Qww QajP Qas6 QDf Qjb Qbz QfD.
Import asm.
Import panLang.
Definition YaB7(p:prog 64):=match p with Store(Var Local k)_=>bool_decide(k=strlit "lp")|_=>false end.
Example no_nested_lane:forallb(YaE YaB7 Y23)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint decoder_suffix n(p:prog 64):option(prog 64):=match n with
|O=>Some p|S k=>match p with Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>decoder_suffix k q|_=>None end end.
Fixpoint only_suffix n(p:prog 64):bool:=match n with
|O=>true|S k=>match p with Seq a q=>excludes_site YaB7 Y23 a &&only_suffix k q
|Dec _ _ _ q=>only_suffix k q|DecCall _ _ f _ q=>Y23 f &&only_suffix k q|_=>false end end.
Lemma Yksa {F} n:forall p cut(s u:state 64 F)q,
decoder_suffix n p=Some cut ->only_suffix n p=true ->code s=Yi ->
reached p s q u ->YaB7 q=true ->exists z,reached p s cut z /\reached cut z q u.
Proof.
induction n;intros p cut s u q Cut Check C At Mark.
- injection Cut as <-;exists s;split;[constructor|exact At].
- destruct p;try discriminate Cut;cbn[decoder_suffix]in Cut;cbn[only_suffix]in Check;
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)];try discriminate Mark.
all:assert(Ce:code en=Yi)by exact(Ye5 _ _ _ _ C Edge).
all:assert(First:reached _ s a en)by exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge).
all:inversion Edge;subst.
all:try apply andb_true_iff in Check as[L R].
all:try solve[pose proof(YaT _ _ no_nested_lane _ _ _ _ C L More);congruence].
all:try solve[match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ no_nested_lane _ _ _ _ _ _ C E L)as Off end;
pose proof(YaT _ _ no_nested_lane _ _ _ _ Ce Off More);congruence].
all:destruct(IHn _ _ _ _ _ Cut ltac:(assumption)Ce More Mark)as(z & Path & Last);
exists z;split;[exact(Yn _ _ _ _ _ _ First Path)|exact Last].
Qed.
Definition Yal5:exp 64:=RField 2(Var Local(strlit "f1")).
Definition YbCz:prog 64:=If(Cmp Lower(Const(n2w 32))Yal5)
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 22)])Skip.
Definition guard_header(p:prog 64):=match p with
|Seq(If(Cmp Lower(Const n)(RField _(Var Local k)))_ _)_=>bool_decide(n=n2w 32)&&bool_decide(k=strlit "f1")
|_=>false end.
Definition YiYl:=Eval vm_compute in List.find(fun n=>match decoder_suffix n decoder_body with
|Some p=>guard_header p|None=>false end)(List.seq 0 42).
Definition YdiP:=match YiYl with Some n=>n|None=>O end.
Definition YcId:=match decoder_suffix YdiP decoder_body with Some p=>p|_=>Skip end.
Definition YbBY:=match YcId with Seq _ tail=>tail|_=>Skip end.
Example guard_shape:decoder_suffix YdiP decoder_body=Some YcId /\
only_suffix YdiP decoder_body=true /\YcId=Seq YbCz YbBY /\
excludes_site YaB7 Y23 YbCz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YcId YbBY YbCz.
Theorem Ygf1 {F}(en u:state 64 F)q:
code en=Yi ->reached decoder_body en q u ->YaB7 q=true ->
exists st z,reached decoder_body en YcId st /\evaluate(YbCz,st)=(None,z) /\
reached YbBY z q u.
Proof.
intros C At Mark;destruct guard_shape as(Cut & Check & Shape & Outside).
destruct(Yksa YdiP _ _ _ _ _ Cut Check C At Mark)as(st & Region & Within).
pose proof(YN _ _ C _ _ Region)as Cs.
rewrite Shape in Within.
destruct(Ya5(Seq YbCz YbBY)st q u Within)as[(Eq & _)|(a & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- pose proof(YaT _ _ no_nested_lane _ _ _ _ Cs Outside More);congruence.
- eexists;eexists;split;[exact Region|split;eassumption].
Qed.

Local Transparent YbCz.
Local Opaque Yal5.
Lemma Ygsz {F}(s z:state 64 F):code s=Yi ->
evaluate(YbCz,s)=(None,z) -> z=s /\ exists len,eval s Yal5=Some(ValWord len) /\w2n len<=32.
Proof.
intros C E;unfold YbCz in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(eval s Yal5)as[[[len]| | ]|]eqn:Len;try discriminate E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 32:word 64))with 32 in E.
destruct(N.ltb_spec 32(w2n len))as[Big|Fit].
- exfalso;exact(Y8e _ _ _ _ C E Logic.I).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|exists len;auto].
Qed.
End Qa9i.

Module QcCl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qzm Qagq.
Import Qww QajP Qas6 QDf Qjb Qbz QfD.
Import asm.
Import panLang.
Import QZ.
Import Qa9i Qab.
Definition Ycf5:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition Ya2e:=match YbBY with Seq _(Seq _(Seq scan _))=>scan|_=>Skip end.
Definition YcIc:=match YbBY with Seq _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Example scan_prefix_shape:YbBY=Seq YaAk(Seq Ycf5(Seq Ya2e YcIc)) /\
excludes_site YaB7 Y23 YaAk=true /\excludes_site YaB7 Y23 Ycf5=true /\
excludes_site YaB7 Y23 YcIc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Ya2e YcIc decoder_body YbBY YaAk.
Lemma YdCH {F}(s u:state 64 F)a b q:code s=Yi ->excludes_site YaB7 Y23 a=true ->
reached(Seq a b)s q u ->YaB7 q=true ->exists z,evaluate(a,s)=(None,z) /\reached b z q u.
Proof.
intros C Left At Mark;destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(p & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[pose proof(YaT _ _ no_nested_lane _ _ _ _ C Left More);congruence|eauto].
Qed.
Lemma YeWq {F}(s t:state 64 F):FLOOKUP(locals t)(strlit "f1")=FLOOKUP(locals s)(strlit "f1") ->
eval t Yal5=eval s Yal5.
Proof. intros H;cbn[Yal5 eval];rewrite H;reflexivity. Qed.
Theorem YkrQ {F}(start s u:state 64 F)p xs b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->YaB7 q=true ->
exists x out len,code x=Yi /\reached Ya2e x q u /\Ya x YIe out /\w2n out+56<=scratchStart /\
eval x Yal5=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(Ygf1 en u q C Visit Mark)as(st & z & Region & Guard & Tail).
pose proof(YN _ en C _ _ Region)as Cs;destruct(Ygsz st z Cs Guard)as(-> & len & Len & Fit).
destruct scan_prefix_shape as(Shape & Clear & Reset & End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YaAk st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YdAP start s st p xs decoder_body ls rt YaAk M Base At Here Enter ClearAt eq_refl)as(out & Out & Ext).
destruct(YdCH _ _ _ _ _ Cs Clear Tail Mark)as(mid & Z & After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YdCH _ _ _ _ _ Cm Reset After Mark)as(x & Init & Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached Ya2e x q u).
{ destruct(Ya5 _ _ _ _ Last)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(Ya2e,_)=_ |- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaT _ _ no_nested_lane YcIc y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YIe \/k=strlit "f1" -> FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k Ycf5=true /\framed k YaAk=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybl k Ycf5(proj1 Bind)mid x None Init Logic.I);exact(Ybl k YaAk(proj2 Bind)st mid None Z Logic.I). }
exists x,out,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact Out|]].
split;[exact Ext|split;[rewrite(YeWq st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
End QcCl.

Module QcTN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qzm Qagq.
Import Qww QajP Qas6 QDf Qjb Qbz QfD.
Import asm.
Import panLang.

Import Qab.
Import QcCl Qa9i Qww Qvl QpN QU Qag6 QZ.
Definition scan_test:=Cmp Lower(Var Local(strlit "i"))Yal5.
Definition scan_body:=match Ya2e with While _ body=>body|_=>Skip end.
Definition YeR5:=Op Sub[Op Sub[Yal5;Const(n2w 1)];Var Local(strlit "i")].
Definition YcVC:exp 64:=Op Add[Var Local YIe;Const(n2w 8);
Panop Mul[panLang.Shift ast.Lsr(Var Local(strlit "pos"))(Const(n2w 3));Const(n2w 8)]].
Definition Yc3c:=match scan_body with Dec _ _ _(Dec _ _ _(Seq a _))=>a|_=>Skip end.
Definition YdHr:=match scan_body with Dec _ _ _(Dec _ _ _(Seq _ b))=>b|_=>Skip end.
Example decoder_scan_shape:Ya2e=While scan_test scan_body /\
scan_body=Dec(strlit "pos")One YeR5(Dec(strlit "lp")One YcVC(Seq Yc3c YdHr)) /\
framed(strlit "f1")scan_body=true /\framed YIe scan_body=true /\
excludes_site YaB7 Y23 YdHr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yal5 evaluate.
Lemma scan_live {F}(x:state 64 F)len flag:eval x Yal5=Some(ValWord len) ->
eval x scan_test=Some(ValWord flag) ->flag<>n2w 0 ->
exists i,Ya x(strlit "i")i /\w2n i<w2n len.
Proof.
intros L E NZ;cbn[scan_test eval]in E;rewrite L in E.
destruct(FLOOKUP(locals x)(strlit "i"))as[[[i]| | ]|]eqn:I;try discriminate E.
exists i;split;[exact I|].
change(Some(ValWord(if word_lo i len then n2w 1 else n2w 0))=Some(ValWord flag))in E.
rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n len));[assumption|injection E as <-;contradiction].
Qed.
Lemma Yg1M {F}(x u:state 64 F)q out len:
code x=Yi ->Ya x YIe out ->eval x Yal5=Some(ValWord len) ->
reached Ya2e x q u ->YaB7 q=true ->exists entry i,code entry=Yi /\reached scan_body entry q u /\
Ya entry YIe out /\eval entry Yal5=Some(ValWord len) /\
Ya entry(strlit "i")i /\w2n i<w2n len.
Proof.
remember(clock x)as k;revert x Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros x -> C Out Len At Mark;rewrite(proj1 decoder_scan_shape)in At.
destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- match goal with G:eval _ scan_test=_,NZ:_<>n2w 0 |- _=>
destruct(scan_live _ _ _ Len G NZ)as(i & I & Small)end.
exists(dec_clock x),i;split;[exact C|];split;[exact More|split;[exact Out|split;[exact Len|split;[exact I|exact Small]]]].
- lazymatch goal with E:evaluate(scan_body,dec_clock ?st)=(?r,?z),Good:?r=None \/?r=Some panSem.Continue |- _=>
assert(Sm:clock z<clock st)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in *;lia);
assert(Flow:resumes r)by(destruct Good as[->| ->];exact Logic.I);
destruct decoder_scan_shape as(Shape & _ & F1 & Fo & _);
rewrite <-Shape in More;
refine(IH(clock z)Sm z eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ E)C)_ _ More Mark);
[unfold Ya;rewrite(Ybl _ _ Fo _ _ _ E Flow);exact Out|
rewrite(YeWq(dec_clock st)z(Ybl _ _ F1 _ _ _ E Flow));exact Len]end.
Qed.
Lemma YgEw {F}(s:state 64 F)len i:
eval s Yal5=Some(ValWord len) ->Ya s(strlit "i")i ->
eval s YeR5=Some(ValWord((len-n2w 1)-i)%w).
Proof. intros L I;cbn[YeR5 eval extra.OPT_MMAP];rewrite L,I;reflexivity. Qed.
Lemma YgEu len i: w2n i<w2n len -> w2n len<=32 ->w2n(((len-n2w 1)-i):word 64)%w<32.
Proof.
intros LT B;assert(P:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
Lemma Ygf2 {F}(s:state 64 F)out pos:
Ya s YIe out ->Ya s(strlit "pos")pos ->
eval s YcVC=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w).
Proof.
intros D P;cbn[YcVC eval extra.OPT_MMAP];rewrite D,P.
change(Some(ValWord(out+(n2w 8+(word_lsr pos 3*n2w 8+n2w 0)))%w)=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w)).
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n(word_lsr pos 3))at 1;rewrite word_mul_n2w,word_add_n2w,w2n_lsr;reflexivity.
Qed.
End QcTN.

Module Qavr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qzm Qagq.
Import Qww QajP Qas6 QDf Qjb Qbz QfD.
Import asm.
Import panLang.

Import Qab.
Import QcTN QcCl Qa9i Qas6 QZ.
Lemma YdCG {F} k sh e p(s t:state 64 F)q:
reached(Dec k sh e p)s q t ->YaB7 q=true ->
exists v,eval s e=Some v /\reached p(set_var k v s)q t.
Proof.
intros At Mark;destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(a & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;eauto.
Qed.
Lemma YjnT {F}(s t:state 64 F)e out len i dst:
code s=Yi ->Ya s YIe out ->w2n out+56<=scratchStart ->
eval s Yal5=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n dst<scratchStart.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_ & Body & _ & _ & End).
rewrite Body in At.
destruct(YdCG _ _ _ _ _ _ _ At eq_refl)as(pos & Pos & Mid).
rewrite(YgEw s len i Len I)in Pos;injection Pos as <-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in *.
assert(O:Ya mid YIe out)by(unfold mid,YIe,Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCG _ _ _ _ _ _ _ Mid eq_refl)as(lp & Lp & Seq).
change(eval mid YcVC=Some lp)in Lp;rewrite(Ygf2 mid out pos O P)in Lp;injection Lp as <-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in *.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,Yc3c=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya5 _ _ _ _ Seq)as[(Bad & _)|(a & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ More)as[(_ & Eq)|(a & z & Bad & _)];[symmetry;exact Eq|].
destruct Put as(rhs & Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(Yc3c,_)=_ |- _=>
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaT _ _ no_nested_lane YdHr z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as <-.
assert(Small:w2n pos<32)by exact(YgEu len i Active Bound).
unfold ptr;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem Yb1o {F}(start s:state 64 F)p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
Yinq(set_locals ls(dec_clock s)).
Proof.
intros M Base At Here Enter e u dst Visit Read.
pose proof(YN _ _(proj1 M)_ _ At)as C;pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
destruct(YkrQ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)
as(x & out & len & Cx & Scan & Out & Ext & Len & Bound).
destruct(Yg1M x u _ out len Cx Out Len Scan eq_refl)as(entry & i & Ce & In & O & L & I & Active).
exact(YjnT entry u e out len i dst Ce O Ext L I Active Bound In Read).
Qed.
End Qavr.

Module QaA1.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop QcT QfT Qtl Qas6 Qa8 Qbl QajP Qs1 Qavr QiN Qau7.
Definition YdV4 f:=Yg30 f ||bool_decide(f=strlit "htab_set").
Definition Ye9u f:=account_writer f &&negb(YdV4 f).
Example setter_account_frames:forallb(call_frame_check YdV4 Ye9u 12 10)YbBI=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YklZ input ctxt s0 k en addr initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached QG.entry_call start YaF en ->scratchStart<=w2n addr ->
(forall p args,YJ p(strlit "htab_set")args ->YcC YaF en(Yl7 addr initial)p(strlit "htab_set")args) ->
(forall p args,YJ p(strlit "decode_account_from_leaf")args ->
YcC YaF en(Yl7 addr initial)p(strlit "decode_account_from_leaf")args) ->
forall p f args,List.In f YbBI ->YJ p f args ->
YcC YaF en(Yl7 addr initial)p f args.
Proof.
intros D start Root Floor Data Decode p f args Query Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
refine(Yehg YdV4 Ye9u 12 YaF en addr C initial _ _ 10 p f args
((proj1(forallb_forall _ _))setter_account_frames f Query)Here).
- intros q g xs Hash Call u b ls rt r t Visit Val Enter E Flow;unfold YdV4 in Hash;apply orb_true_iff in Hash as[Hash|Setter].
2:{ apply bool_decide_spec in Setter;subst g;exact(Data q xs Call u b ls rt r t Visit Val Enter E Flow). }
unfold Yg30 in Hash;apply orb_true_iff in Hash as[Hash|Dec].
2:{ apply bool_decide_spec in Dec;subst g;exact(Decode q xs Call u b ls rt r t Visit Val Enter E Flow). }
apply bool_decide_spec in Hash;subst g.
exact(Yepl start en u t q xs b ls rt r M Base Root Visit Call Enter E Flow
(Yij addr initial)ltac:(intros a Eq;change(a=addr)in Eq;subst;exact Floor)Val).
- intros q u g xs b ls rt Visit Call Class Enter;pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold Ye9u in Class;apply andb_true_iff in Class as[Class NoHash].
destruct(Yhuf _ Class)as[Eq|[Eq|Other]].
+ subst g;assert(G:Yhq start(strlit "empty_trie_root")).
{ change(Yhq s0(strlit "empty_trie_root"));eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(YbBB start u q xs b ls rt addr M Base G All Call Enter Floor).
+ subst g;destruct(Yc3S start M Base(YcUi _ _ D)q u All)as(buf & Buf & End).
destruct Enter as(vs & A & L & Tick);pose proof(YN _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Yda9(set_locals ls(dec_clock u))buf addr Cu Buf ltac:(lia)).
+ unfold account_remaining in Other;apply existsb_exists in Other as(z & In & Eq);apply bool_decide_spec in Eq;subst z.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
* discriminate NoHash.
* discriminate NoHash.
* discriminate NoHash.
* exact(Yjdm input ctxt s0 k _ _ _ _ _ _ _ addr D Root Visit Call Enter Floor).
Qed.
End QaA1.

Module Qbtv.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch QaU Qgn QoZ QG QU QbD Qac QbA.
Open Scope N_scope.

Local Abbreviation root := QG.entry_call.
Local Abbreviation truncate := (Yh guestFn_htab_truncate).
Local Abbreviation rollback := (Yh guestFn_rollback_child_access).
Definition storage_tail := Seq(YT1 176 272) (panLang.Return(panLang.Const(n2w 0))).
Definition YcYC(f:funname) := bool_decide(f=strlit "htab_truncate").
Definition Yd2U(p:prog 64) := match p with
| Call _ f _ | DecCall _ _ f _ _ => YcYC f
| _ => false end.
Definition YffM(p:prog 64) := match p with
| Dec a One _(Seq(While(Cmp Lower(Var Local b)_)_) (panLang.Return _)) =>
bool_decide(a=strlit "stride" /\ b=strlit "n")
| _ => false end.
Definition Yb9C(p:prog 64) := match p with
| Seq(Call _ f _) (panLang.Return _) => YcYC f
| _ => Yd2U p end.

Example truncate_call_catalogue :
YeS Yd2U root = [YT1 168 264;YT1 176 272].
Proof. vm_compute;reflexivity. Qed.
Example truncate_entry_checks :
forallb(YqF YffM YcYC) (functions guestAst)=true /\
forallb(YaE(YhI YffM(fun _=>false)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example rollback_parent_catalogue :
YeS(Yi6 Yb9C)root = [rollback;storage_tail].
Proof. vm_compute;reflexivity. Qed.
Example rollback_part_checks :
forallb(YqF Yb9C(fun _=>false)) (functions guestAst)=true /\
forallb(YaE(YhI Yb9C(Yi6 Yb9C)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque Yi evaluate.
Lemma Ye2E {F} (start s:state 64 F)p :
code start=Yi -> reached root start p s -> Yb9C p=true ->
exists q u,reached root start q u /\ child_run q u p s /\ (q=rollback \/ q=storage_tail).
Proof.
intros Code At Part. destruct rollback_part_checks as[Decl Parents].
destruct(Ygb Yb9C(Yi6 Yb9C) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl At Part)
as(q & u & R & Edge & [Mark|(f & args & ls & rt & Bad & _)]).
2: discriminate Bad.
pose proof(Yc9 _ _ _ _ _ Code R Mark)as Found.
rewrite rollback_parent_catalogue in Found. exists q,u;split;[exact R|split;[exact Edge|]]. destruct Found as[<-|[<-|[]]];auto.
Qed.

Lemma YktJ {F} (start s:state 64 F) :
code start=Yi -> reached root start storage_tail s ->
exists u,reached root start rollback u /\ evaluate(YT1 168 264,u)=(None,s).
Proof.
intros Code At. destruct(Ye2E start s storage_tail Code At eq_refl)
as(q & u & Parent & Edge & [->| ->]);inversion Edge;subst;eauto.
Qed.

Definition Ye2F {F} (start caller:state 64 F) (Ywq saved_slot:N) :=
(Ywq=168 /\ saved_slot=264 /\ reached root start rollback caller) \/
(Ywq=176 /\ saved_slot=272 /\
exists before,reached root start rollback before /\ evaluate(YT1 168 264,before)=(None,caller)).

Lemma YktS {F} (start caller:state 64 F)site :
code start=Yi -> reached root start site caller -> Yd2U site=true ->
exists ti ni,site=YT1 ti ni /\ Ye2F start caller ti ni.
Proof.
intros Code R Mark. pose proof(Yc9 _ _ _ _ _ Code R Mark)as Found.
rewrite truncate_call_catalogue in Found.
destruct Found as[<-|[<-|[]]].
- exists 168,264;split;[reflexivity|left;repeat split].
destruct(Ye2E start caller _ Code R eq_refl)
as(q & u & At & Edge & [->| ->]);inversion Edge;subst;assumption.
- exists 176,272;split;[reflexivity|right;repeat split].
destruct(Ye2E start caller _ Code R eq_refl)
as(q & u & At & Edge & [->| ->]);inversion Edge;subst.
eapply YktJ;eassumption.
Qed.

Example truncate_decl : FLOOKUP Yi(strlit "htab_truncate") =
Some([(strlit "t",One);(strlit "n",One)],(truncate,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YfC5 {F} (s:state 64 F)off v :
eval s(Ykx off)=Some v -> exists child,Ya s(strlit "child")child.
Proof.
unfold Ykx;cbn[eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s) (strlit "child"))as[[[child]| | ]|]eqn:C;try discriminate.
intro;exists child;exact C.
Qed.

Lemma YdmV {F} (s:state 64 F)child off value :
Ya s(strlit "child")child -> eval s(Ykx off)=Some value ->
memaddrs s(child+n2w off)%w /\ value=ValWord(Y8(memory s)child off).
Proof.
intros C E. change(eval s(panLang.Load One(increment(strlit "child") (n2w off)))=Some value)in E.
cbn[eval]in E;rewrite(Ybc s _ _ _ C)in E.
cbn[mem_load mem_load_f ValWord is_wf_shape]in E.
destruct(classical_dec _)as[Dom|];[|discriminate E].
rewrite(loaded_word(memory s) (child+n2w off)%w)in E. injection E as <-;auto.
Qed.

Theorem YeWm {F} (start entry:state 64 F) :
code start=Yi -> reached root start truncate entry ->
exists caller child ti ni,
Ye2F start caller ti ni /\ reached root start(YT1 ti ni)caller /\
Ya caller(strlit "child")child /\
memaddrs caller(child+n2w ti)%w /\ memaddrs caller(child+n2w ni)%w /\
memory entry=memory caller /\
Ya entry(strlit "t") (Y8(memory caller)child ti) /\
Ya entry(strlit "n") (Y8(memory caller)child ni).
Proof.
intros Code R. destruct truncate_entry_checks as[Decl Parents].
destruct(Ygb YffM(fun _=>false)YcYC Decl Parents
root start entry truncate Code eq_refl eq_refl R eq_refl)
as(site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold YcYC in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yd2U site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(YktS start caller site Code At Mark)as(ti & ni & -> & Prefix).
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ykx ti))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(Ykx ni))as[saved|]eqn:N;[|discriminate].
injection Args as <-. destruct(YfC5 caller ti tab T)as(child & C).
destruct(YdmV caller child ti tab C T)as(Dt & ->).
destruct(YdmV caller child ni saved C N)as(Dn & ->).
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),truncate_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists caller,child,ti,ni;repeat split;assumption.
Qed.
End Qbtv.

Module QaUp.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qbtv QG QJ QQ Qbeb QatI QbA QbfA QsH.
Open Scope N_scope.

Definition Yfnc {F}(start:state 64 F):=forall caller child ti ni entry,
Ye2F start caller ti ni ->Ya caller(strlit "child")child ->
reached QG.entry_call start(Yh guestFn_htab_truncate)entry ->
memory entry=memory caller ->
let m:=memory caller in let tab:=Y8 m child ti in let saved:=Y8 m child ni in
Ya entry(strlit "t")tab ->Ya entry(strlit "n")saved ->
w2n saved<w2n(Y8 m tab 24) ->Y8 m tab 56<>n2w 0 ->
(exists fuel depth n,rollback_pass_bound fuel depth m tab saved=Some n /\ N.of_nat n<=2^64) \/
YdH0(Yh guestFn_htab_truncate)entry.

Theorem YhwF {F}(start:state 64 F):
code start=Yi ->Yfnc start ->
Ycj QG.entry_call start(Yh guestFn_htab_truncate)(8+YabR(2^64)).
Proof.
intros Code Active s r t k At Map Run Done Work.
destruct(YeWm start s Code At)as(c & child & i & j & Prefix & Call & Ch & _ & _ & Mem & T & N).
set(tab:=Y8(memory c)child i)in *;set(saved:=Y8(memory c)child j)in *.
assert(Replay:forall fuel depth n,rollback_pass_bound fuel depth(memory c)tab saved=Some n ->
N.of_nat n<=2^64 ->k<=8+YabR(2^64)).
{ intros fuel depth n Calc Cap;rewrite <-Mem in Calc.
pose proof(Yh7W s t tab saved fuel depth r k n Map T N Calc Run Done Work)as B.
unfold YbOJ,YabR in *;lia. }
destruct(w2n(Y8(memory c)tab 24)<=?w2n saved)eqn:Paid.
- apply(Replay O O O);[cbn[rollback_pass_bound];rewrite Paid;reflexivity|cbn;lia].
- destruct(classical_dec(Y8(memory c)tab 56=n2w 0))as[Empty|Live].
+ apply(Replay 1%nat O 1%nat);[cbn[rollback_pass_bound];rewrite Paid,Empty;reflexivity|cbn;lia].
+ apply N.leb_gt in Paid.
destruct(Active c child i j s Prefix Ch At Mem T N Paid Live)as[(fuel & depth & n & Calc & Cap)|Repairs].
* exact(Replay fuel depth n Calc Cap).
* exact(YkUU _ _ Repairs s r t k(reached_root _ _)Map Run Done Work).
Qed.
End QaUp.

Module Qdjh.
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
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QbMO.
Import alignment.
Lemma YeZG {F} key off width q cap stride d(s t:state 64 F)tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,YwB s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
YJc s tab heap cap stride ->
evaluate(YacV key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),YJc w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
Yj w tab off=panSem.Word heap /\ aligned 3 next /\ (forall cell,(w2n cell+8<=w2n heap \/w2n Yy<=w2n cell) ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code & T & Loc & N & Hp & Below & Limit)E.
destruct(Yex1 key _ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(Width _ Loc))E)
as(u & fin & next & Exact & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:Ya u(strlit "t")tab /\ YwB u cap stride /\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old & Str);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (YeB off)_ heap((cap+1)*d)Cu Dest(YaVN _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local key)_ _(Ybc v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YwB w cap stride)by(unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YJc;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(destruct Low;[left;lia|right;nia]);rewrite Mu;reflexivity.
Qed.
End Qdjh.

Module Qdji.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import QaZG Qa0O.
Import QaL.
Import Qabf Qdjh.
Theorem YiWR {F}(s t:state 64 F)tab heap cap stride ret:
YJc s tab heap cap stride ->YjO cap stride ->YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n Yy<=w2n cell) ->
(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold YN9 in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(YeZG(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes & w & fin & Ew & KRoom & _ & _ & KeepK & R1 & F1).
destruct(YeZG(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order & x & z & Ex & NRoom & _ & _ & KeepN & R2 & F2).
destruct(YeZG(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop & y & last & Ey & ORoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(YcR2 y last tab cap ret Ty Ny R3)as End.
rewrite <-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try(apply Apart;unfold YFK;tauto);lia.
Qed.
Theorem YiXe {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n Yy<=w2n cell) ->
(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YiWR st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qdji.

Module Qadf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import QaoI Qd0.
Import QcfX.
Import Parameters SourceSemantics.
Import QAb QaZF Q2w QcfN QbRI Qjd Qk3 QcB8.
Import QaI QcpV QbcW QHy Qmi Qc9 Qja.
Import QcfY QfJ QBA Qds.

Import QagC QlN QkU QaF.
Import Qk9 Qid.
Import Qabf Qacg QkN Qse Qa7.
Import Qdji.
Lemma YiWX {F}(s t:state 64 F)tab heap cap stride idx:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w stride) ->Yaj s tab 64 idx ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
Yaj t tab 64 idx /\(forall cell,(w2n cell+8<=w2n heap \/w2n Yy<=w2n cell) ->
(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim(Dc & Cap) (Ds & Str) (Dn & Idx)Fit Large E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- split;[change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(Yewx en mid tab heap cap stride 64 ret ltac:(auto)Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body)as Keep.
change(Yj mid tab 64=panSem.Word idx);change(Yj mid tab 64=Yj en tab 64)in Keep;exact(eq_trans Keep Idx).
- exact(YiXe en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem YgrR {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n Yy<=w2n cell) ->
(forall off,(YFK off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(Test:eval two Yza=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(YiWX two u tab heap cap stride next Code T2 Hp Low Lim(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot & Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
exact(eq_trans(YaNU u finish tab next ret Tu Slot End cell Dist)(Frame cell Below(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(YaNU two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.
End Qadf.

Module Qdjj.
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
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY.
Import Qa0 Qex.
Import Q7t.
Import QwX QbbG.
Import QbB5 Q2i QkX QanN QBA.
Import QwH QabF QLC QbIT Q27.
Import QcB9 Qzl Qg0 QaL.
Import Qabf Qadf.
Theorem YiXm {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
2<=cap ->cap<w2n idx<=cap+1 ->YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (exists ns ord,YlR tab ns ord(2*cap) /\w2n heap<=w2n ns /\Yaj t tab 40 ns) /\
(forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.


assert(Fit:YjO cap stride /\ YjW cap stride).
{ unfold YjO,YjW;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YaHB entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbHz entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(YaSt entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> & Header).
unfold YaXi in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
pose proof Lz as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(YbsV pre fin tab ns idx bit ret Tp(YaS _ _ _)Bp Ns Tail)as(Id & Domains & Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_ & _ & Space & _);lia|split].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ pose proof(YdBr pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(_ & _ & Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell High;transitivity(memory pre cell).
+ change(memory fin cell=memory pre cell);rewrite Writes,YUG;[reflexivity|].
apply(YaPR tab ns ord(2*cap)idx cell Range ltac:(lia));right;destruct Range as(_ & NR & OR);lia.
+ apply(YgrR entry z tab heap cap stride idx _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell(or_intror High)).
intros off A E;apply(f_equal w2n)in E;unfold YFK in A;rewrite Yq in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qdjj.

Module Qdjk.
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
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qbfy QKv QBA QbV5.
Import QbIT QkX.
Import Qzl QcfZ Qg0 QaL QcpW.
Import QiA QbvL QcTt Qse.
Import Qdjj QanN.
Theorem YjhU {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros(Layout & Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YiXm entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns & ord & Range & After & Ns) & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros cell High;transitivity(memory pre cell).
- assert(NodeOut:Yu4 cell ns((2*cap+1)*32))by(right;destruct Range as(_ & NR & OR);lia).
eapply(Yc5h pre fin tab ns ord(2*cap)ni nl n p ret cell Range ltac:(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt heap);lia);lia)NodeOut ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaS _ _ _));[apply Yav;[discriminate|exact L]|apply Yav;[discriminate|exact N]|apply Yav;[discriminate|exact P]|exact Tail].

- exact(Frame cell High).
Qed.
Theorem Yizf {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros(Lay & Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell High;transitivity(memory pre cell).
- assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(YjhU pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YP _ _ _ _ Call M)
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Tail cell High).
- apply(YfgO entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia)Pos Lay Call);right;change(w2n Yy)with 2952790016 in High;lia.
Qed.
End Qdjk.

Module Qdjl.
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
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import QBA Qaii.
Import QcBU QkX.
Import QcTu QiA QaL Qg0.
Import Qdjk.
Theorem Yk4n {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell High;change(memory(Yl t)cell=memory(Yl s)cell);rewrite <-Final,<-Fr.
assert(Hpu:Yo u heap)by(change(Yo(Yl u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
destruct(N.lt_ge_cases(w2n next)cap)as[Free|Edge].
- apply(YfpQ u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia)Pos BN BP Mu Tu Du Vu I P Tail);right;change(w2n Yy)with 2952790016 in High;lia.
- exact(Yizf u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min ltac:(lia)Pos BN BP Mu Tu Du Vu I P Tail cell High).
Qed.
End Qdjl.

Module QYV.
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
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import QcBV QkX QbIT.
Import QcTv QiA Qzl QcTw Qdk QaL Qg0.
Import Qdjl.
Theorem Yh7g {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros cell High;change(memory(Yl t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(YfVB pre fin nodes leaf value(Some(panSem.Return ret))cell).
+ apply(Ydn pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ intro Eq;apply(YaPR tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia)ltac:(right;destruct Range as(_ & NR & OR);lia));exists 8;split;[cbn;tauto|exact Eq].
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros cell High;change(memory(Yl t)cell=memory s cell);rewrite Frame.
exact(Yk4n pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)Side Opp Path New cell High).
Qed.
Theorem YbMB {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret:
YxL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros((Lay & Head) & root & live & tag & Routed & Before)Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros cell High;change(memory last cell=memory(Yl s)cell);rewrite <-F0.
apply(Yh7g st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact High.
Qed.
End QYV.

Module QbRN.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop QcT QfT Qtl Qas6 Qa8 Qbl QajP Qs1 Qavr QiN Qau7.
Import Qad Qae QYV Qco QfL QpO QbI Qdk QfJ.
Definition Ya2y {F}(s:state 64 F)(tab:word 64):=exists hp limit size stride,
Yo s hp /\w2n tab+88<=w2n limit /\w2n limit<=w2n hp /\w2n hp<=w2n Yy /\YkQ size /\
(YyJ s limit tab size stride YzC \/YGA s limit tab size stride).
Lemma YhOH {F}(s t:state 64 F)field holder tab key addr r:
mapped s ->YDl s field holder tab key ->Ya2y s tab ->w2n Yy<=w2n addr ->
evaluate(Yh guestFn_htab_set,s)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Fields(hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape)High E Done.
destruct(Yayr s t r(proj1 M)E Done)as(rv & ->).
unfold YDl in Fields;destruct(YT0 field)as[[g off]name];destruct Fields as(_ & _ & _ & T & K & V).
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(Ya3V s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay E);right;lia.
- exact(YbMB s t tab hp ks ns ord pos size stride(2*half)next _ key rv R(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)H ltac:(lia)Hi M T V K W E addr High).
Qed.
End QbRN.

Module QXM.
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
Import Qdp Qco QLZ.
Import QXj.
Section UnionFootprint.
Context {F:Type}(initial start:state 64 F)(src dst:word 64)(size stride lanes:N)(segments:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis S:Ya start(strlit "src")src.
Hypothesis D:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:YkQ size.
Hypothesis Str:stride=8*lanes.






End UnionFootprint.
End QXM.

Module Q3S.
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
Definition Yg3f(small large:word 64->N->Prop):=
forall b len a,small b len ->YA b len a ->exists c n,large c n /\YA c n a.
Lemma YlfW {F}(s:state 64 F)src size small large:
YbQv src size small s ->Yg3f small large ->YbQv src size large s.
Proof.
intros View Cover t Dom Same.
destruct(View t Dom ltac:(intros b n a H A;destruct(Cover b n a H A)as(c & len & C & W);exact(Same c len a C W)))as(cnt & Count & Rows).
exists cnt;split;[exact Count|];intros i I.
destruct(Rows i I)as(ks & stride & ord & leaf & K & S & O & V & Fits & Words).
exists ks,stride,ord,leaf;repeat first[split;[assumption|]|exact Fits].
intros a W;destruct(Words a W)as(b & n & B & A);exact(Cover b n a B A).
Qed.
Theorem YiAQ {F}(s:state 64 F)src size(segments:word 64->N->Prop):
w2n src+88<=dimword 64 ->Yaj s src 24(n2w 0) ->
(exists b n,segments b n /\YA b n(src+n2w 24)%w) ->YbQv src size segments s.
Proof.
intros Fit[D V] (b & n & B & A)t Dom Same;exists(n2w 0);split.
- split;[rewrite Dom;exact D|unfold Yj in *;rewrite(Same b n _ B A);exact V].
- intros i I;change(w2n i<0)in I;lia.
Qed.
Theorem YhBo {F}(s:state 64 F)src ks ns ord size stride lanes cap pos next segments:
YxL s src ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->
Yg3f(Ytq src ks ns ord cap stride)segments ->YbQv src size segments s.
Proof.
intros R Nx Al St Cov;eapply YlfW;[|exact Cov].
apply(YkVH s src ks ns ord size stride lanes cap pos next _ R Nx Al St);unfold Ytq;auto.
Qed.
End Q3S.

Module QaYz.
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
Definition YluZ tab ks ns ord cap stride(a:word 64):=
exists b len,Ytq tab ks ns ord cap stride b len /\YA b len a.
Definition YlVw {F}(st:state 64 F) (tab ks ns ord:word 64) (size stride lanes cap:N) (pos next:word 64)
(Nx:w2n next<=cap)(Al:aligned 3 ks)(Step:stride=8*lanes)(Width:YkQ size):heap_assertion.
Proof.
refine {|cells:=YluZ tab ks ns ord cap stride;
holds:=fun mem=>YxL(set_memory mem st)tab ks ns ord size stride cap pos next|}.
intros m m' Same R;apply(YaHm(set_memory m st)(set_memory m' st)tab ks ns ord size stride lanes cap pos next R Nx Al Step Width eq_refl eq_refl).
intros b len a Reg Word;apply Same;exists b,len;auto.
Defined.
End QaYz.

Module QoG.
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
Import QY QaI.

Import Qbs Qh3 QaY.
Local Abbreviation new_body := (Yh guestFn_htab_new).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Definition YaJS name off:exp 64:=panLang.Load One(YUA name(n2w off)).
Definition YAH off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[YaJS(strlit "bs")off;YaJS(strlit "ts")off].
Definition Y3c:list N:=[24;8;40;16;48].
Definition Yv7:=match Yh guestFn_merge_tx_into_block with
Seq _(Seq _(Seq _(Seq _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Example installed_union_order:Yh guestFn_merge_tx_into_block=
fold_right(fun off tail=>Seq(YAH off)tail)Yv7 Y3c.
Proof. reflexivity. Qed.
Lemma YaJT {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)name=Some(ValWord base) ->Yaj s base off tab ->
eval s(YaJS name off)=Some(ValWord tab).
Proof.
intros G(D & H);change(eval s(Ya7 name off)=Some(ValWord tab)).
apply(YNt s(Yfl name off)_ tab(Ydy s _ base off G)D H).
Qed.
Lemma Yavf {F}(s t:state 64 F)off bs ts src dst:
code s=Yi ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
Yaj s bs off dst ->Yaj s ts off src ->evaluate(YAH off,s)=(None,t) ->
exists en finish ret,child_run(YAH off)s union_body en /\
Ya en(strlit "dst")dst /\Ya en(strlit "src")src /\Yl en=Yl s /\
evaluate(union_body,en)=(Some(panSem.Return ret),finish) /\Yl t=Yl finish.
Proof.
intros Code B T Dest Source Run;destruct(YcW s t None _ _ Run)as(p & ls & sh & ret & fin & Enter & E & Frame & _).
pose proof Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(YaJT s _ bs off dst B Dest),(YaJT s _ ts off src T Source)in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,union_decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?x)=_=>exists x,fin,ret end;split;[eapply called_run;exact Enter|].
repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End QoG.

Module QdV.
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
Definition YdR off key:prog 64:=Call(Some(None,None))(strlit "htab_set")
[YaJS(strlit "ts")off;Var Local(strlit key);panLang.Const(n2w 1)].
Definition Ymp body:=match body:prog 64 with Seq _ tail=>tail|_=>Skip end.
Example installed_account_marks:
Yh guestFn_get_account_optional=Seq(YdR 8 "addr")(Ymp(Yh guestFn_get_account_optional)) /\
Yh guestFn_get_pre_state_account_optional=Seq(YdR 8 "addr")(Ymp(Yh guestFn_get_pre_state_account_optional)).
Proof. split;reflexivity. Qed.
Lemma YkP {F}(s t:state 64 F)off name base src key:
code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) ->
Yaj s base off src ->Ya s(strlit name)key ->evaluate(YdR off name,s)=(None,t) ->
exists en fin ret,Ya en(strlit "t")src /\Ya en(strlit "key")key /\Ya en(strlit "value")(n2w 1) /\
Yl en=Yl s /\evaluate(setter,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros C G Cell Key Run;destruct(YcW s t None _ _ Run)as(p & ls & sh & ret & fin & (vs & Args & Lookup & Tick) & E & Frame & _).
cbn[extra.OPT_MMAP]in Args;rewrite(YaJT s _ base off src G Cell)in Args.
change(eval s(Var Local(strlit name)))with(FLOOKUP(locals s)(strlit name))in Args.
unfold Ya in Key;rewrite Key in Args;cbn[eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>exists st,fin,ret end;repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End QdV.

Module QlY.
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
Definition YfvC:=Call(Some(None,None))(strlit "htab_set")(Ynp block_reads).

Lemma Yoj {F}(s t:state 64 F)owner tab ret:
code s=Yi ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->Yaj s owner 72 tab ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists en fin v key,Yl en=Yl s /\Yl t=Yl fin /\
Ya s(strlit "addr")key /\Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")(n2w 1) /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),fin).
Proof.
intros C Bs Slot Run.
change(evaluate(Seq YfvC(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB YfvC _ _ _ _ eq_refl Run)as(u & Mark & Done).
rewrite evaluate_eqn in Done;injection Done as _ <-.
destruct(YcW s u None _ _ Mark)as(p & ls & sh & v & fin & Enter & Body & Exit & _).
destruct(YA0 s block_reads p ls sh C Enter)as(-> & h & actual & key & Fields & Addr).
set(en:=set_locals ls(dec_clock s))in *.
change(YDl en block_reads h actual key)in Fields;pose proof Fields as(G & Dom & Cell & T & K & V).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord h))in G;rewrite Bs in G;injection G as <-.
change(Yj s owner 72=panSem.Word actual)in Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
exists en,fin,v,key;exact(conj eq_refl(conj Exit(conj Addr(conj T(conj K(conj V Body)))))).
Qed.
Theorem YcPc {F}(s t:state 64 F)owner tab frontier size stride ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->Yaj s owner 72 tab ->
YyJ s frontier tab size stride YzC ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YGA t frontier tab size stride /\
forall a,w2n frontier<=w2n a ->memory t a=memory s a.
Proof.
intros M Bs Slot Empty Run.
destruct(Yoj s t owner tab ret(proj1 M)Bs Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
change(YyJ(Yl s)frontier tab size stride YzC)in Empty;rewrite <-Entry in Empty.
destruct Empty as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *.
destruct(YaGW en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word(n2w 1))v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Body)as(Gl & Ready).
split;[change(globals(Yl t)=globals s);rewrite Exit,<- (f_equal(@globals _ _)Entry:globals en=globals s);exact Gl|split].
- change(YGA(Yl t)frontier tab size stride);rewrite Exit.
exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact(Yca0 fin tab ks ns ord size stride cap ltac:(unfold cap;lia)Ready)|].
change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in *;repeat split;assumption||lia.
- intros a Bound;change(memory(Yl t)a=memory s a);rewrite Exit,<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(Ya3V en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap _ v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Body a(or_intror(N.le_trans _ _ _ End Bound))).
Qed.
End QlY.

Module Qn4.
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
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Y2q:=match Yh guestFn_process_unchecked_system_transaction with Seq _ q=>q|_=>Skip end.
Definition fresh_tx_call:prog 64:=Call(Some(None,None))(strlit "state_fresh_tx")[].
Lemma Yhll {F}(s t:state 64 F)bind sh fn key tail callee psh val ret:
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->Ya s key val ->
evaluate(DecCall bind sh fn[Var Local key]tail,s)=(Some(panSem.Return ret),t) ->
exists en fin v,Ya en(strlit "addr")val /\Yl en=Yl s /\evaluate(callee,en)=(Some(panSem.Return v),fin).
Proof.
intros Decl K Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & z & u & Args & Lookup & Entry & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Entry with evaluate(_,?st)=_=>exists st,z,v end;split;[reflexivity|split;[reflexivity|exact Entry]].
Qed.
End Qn4.

Module Qc1.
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
Import Qab QafZ QaO QaT QdR Qcq Qav.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f[]=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(YaE fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(YaE fresh_tx_site Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT fresh_tx_site Yjl fresh_tx_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

Theorem Ycxn {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
Yo t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n Yy /\
records_in_order t base(Yaa base(n2w 72))stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site)as(base & Ptr & Low & Fit & Al).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcSU st u base v Ms Ptr(conj Low Fit)Exec)as(Ts & stop & H & A & R & Rows)end.
exists base,stop;split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(YbNz u(set_locals(locals s)u)_ _ _ _ eq_refl Rows).
Qed.
End Qc1.

Module Qcf7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QiL.
Definition Ybg2(w:word 64):=w2n w mod 32.
Lemma YeHT n:Ybg2(n2w n)=n mod 32.
Proof.
unfold Ybg2;rewrite w2n_n2w;set(d:=dimword 64).
pose proof(N.div_mod n d ltac:(unfold d;discriminate))as D.
replace n with(n mod d + ((n/d)*576460752303423488)*32)at 2 by(unfold d in *;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite N.mod_add by lia;reflexivity.
Qed.
Lemma YjzW(a b:word 64):Ybg2(a+b)%w=(Ybg2 a+Ybg2 b)mod 32.
Proof. unfold word_add;rewrite YeHT;unfold Ybg2;apply N.add_mod;lia. Qed.
Lemma YjzX(i:word 64):Ybg2(i*n2w 32)%w=0.
Proof. unfold word_mul;rewrite YeHT;change((w2n i*32)mod 32=0);apply N.mod_mul;lia. Qed.
End Qcf7.

Module QQk.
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
Import Qtc Qgk QaX.
Import QcfJ QbMO.
Import QxJ Qcf7.
Import alignment.
Lemma YbTD p chunks:w2n p mod 8=0 ->w2n p+8*chunks+7<dimword 64 ->
w2n(Yaa p(n2w(8*chunks)))=w2n p+8*chunks.
Proof.
intros A Room;unfold Yaa;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
change(dimword 64)with 18446744073709551616 in *;change(2^3)with 8;rewrite !N.mod_small by lia.
pose proof(N.div_mod(w2n p)8 ltac:(lia));pose proof(N.div_mod(w2n p+(8*chunks+7))8 ltac:(lia));pose proof(N.mod_lt(w2n p+(8*chunks+7))8 ltac:(lia));lia.
Qed.
End QQk.

Module Qahl.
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

Theorem YfYY {F}(s t:state 64 F)owner hp src frontier dst stop first later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
88<=w2n owner -> w2n owner+72<=w2n src -> w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n Yy ->record_offset later+8<=72 ->
YzJ s owner src frontier first ->YzJ s owner dst stop later ->
Ya s(strlit name)key ->evaluate(YdR(record_offset first)name,s)=(None,t) ->
globals t=globals s /\YzJ t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff(Slot & Sh & First) (Field & Dh & Later)Key Mark.
destruct(YkP s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(YyJ(Yl s)frontier src(record_key_size first)(record_stride first)YzC)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YaGW en fin src(n2w 1) (record_key_size first)(record_stride first)ks ns ord
(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,YA base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(YatJ en fin src ks ns ord(n2w 0) (record_key_size first)(record_stride first)cap(n2w 1)hp key
(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold Ynz,YS;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-Entry;exact Gl|].
destruct Field as(D & WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yj;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+ exact WordAt.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YMd s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yj;apply(Frame dst 88);try lia.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qahl.

Module Qba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Definition Yf97(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "state_init")|_=>false end.
Definition YcT5:=match prefix_target Yf97[] (Yh guestFn_run_attempt)with Some q=>q|_=>Skip end.
Definition Yec:=match YcT5 with Seq _ q=>q|_=>Skip end.
Definition Ydm f:=negb(existsb(fun n=>bool_decide(f=strlit n))["state_init";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example initialized_tail_checked:
Yf97 YcT5=true /\ YBT Yec=true /\
output_flow false Yec=true /\checked_output_tails Yec=true /\
keeps_key sk_key Ydm Yec=true /\
forallb(entry_ok sk_key Ydm)(functions guestAst)=true /\
forallb(YaE YaPt Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qba.

Module Qbk.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Section Dominance.
Variables cut target:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint Ye0(p:prog 64):bool := cut p || (negb(target p) &&
match p with
|Seq a b|If _ a b=>Ye0 a && Ye0 b
|While _ b|Dec _ _ _ b=>Ye0 b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>allowed f && Ye0 b
|Call _ f _=>allowed f|_=>true end).
Definition cut_entry(item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) ||Ye0(fst(snd(snd item))).
Hypothesis closed:forallb cut_entry(functions guestAst)=true.
Lemma Yild fs f ps q sh:
forallb cut_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,sh)) ->
allowed f=true ->Ye0 q=true.
Proof.
intros T D A.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E).
unfold cut_entry in T;cbn[fst snd]in T;rewrite A in T;exact T.
Qed.
Local Opaque guestAst.
Local Transparent Yi.
Lemma Yfzr {F}(s:state 64 F)f args b ls rt:
code s=Yi -> QJ.entry_call s f args b ls rt ->allowed f=true ->Ye0 b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold Yi in D;exact(Yild(functions guestAst)f ps q sh closed D A).
Qed.
Lemma YhIR {F} p(s:state 64 F)q t:code s=Yi -> child_run p s q t ->
cut p=false ->Ye0 p=true -> Ye0 q=true.
Proof.
intros C Step Off H;destruct Step;try exact H;cbn[Ye0]in H;rewrite Off in H;
apply andb_true_iff in H as[_ H];try exact H.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;destruct(negb _);tauto.
- eapply Yfzr;[exact C|eassumption|].
destruct kind as[[dst[[tag[k h]]|]]|];try exact H;apply andb_true_iff in H;tauto.
- eapply Yfzr;[exact C|eassumption|];apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
Qed.
Theorem Yft {F} root(start:state 64 F)p s:
code start=Yi ->Ye0 root=true ->Ye0 p=false ->reached root start p s ->
exists q u,cut q=true /\reached root start q u /\reached q u p s.
Proof.
intros C Init Bad At.
assert(All:forall q u,reached root start q u ->Ye0 q=true \/
exists b v,cut b=true /\reached root start b v /\ reached b v q u).
{ intros q u Visit;induction Visit as[|a x b v Prefix IH Edge];[left;exact Init|].
destruct IH as[Safe|(cmd & en & K & From & Path)].
- destruct(cut a)eqn:K;[right;exists a,x;split;[exact K|split;[exact Prefix|eapply reached_child;[apply reached_root|exact Edge]]]|].
left;exact(YhIR _ _ _ _(YN _ _ C _ _ Prefix)Edge K Safe).
- right;exists cmd,en;split;[exact K|split;[exact From|eapply reached_child;eassumption]]. }
destruct(All _ _ At)as[Q|Passed];[congruence|exact Passed].
Qed.
End Dominance.

Definition Yd6(p:prog 64):bool:=match p with
|Seq Skip(Dec k _ _(Dec n _ _ _))=>bool_decide(k=strlit "txs") && bool_decide(n=strlit "ntx")
|_=>false end.
Definition YbzY(p:prog 64):bool:=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Definition outside_names(bad:list mlstring)f:=negb(existsb(fun n=>bool_decide(f=n))bad).
Definition YLF:=outside_names(map strlit
["execute_block";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example unique_initialized_tail:YeS Yd6 QG.entry_call=[Yec].
Proof. vm_compute;reflexivity. Qed.
Example system_tail_dominance_checked:
forallb(cut_entry Yd6 YbzY YLF)(functions guestAst)=true /\
Ye0 Yd6 YbzY YLF QG.entry_call=true /\
Ye0 Yd6 YbzY YLF YeX=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qbk.

Module Qfz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qby QaD2 Qct QaM Qe7 Qbb Qlm Qae Qad QaS Qag Qah QcA Qaf QhG Qab Qdr QaB Qty Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybnj:=match Qbb.journal_tail with Seq _ q=>q|_=>Skip end.
Definition YljE(p:prog 64):=match p with Seq a _=>Yc9R a|_=>false end.
Example initializer_to_key:
prefix_target YljE[] (Yh guestFn_state_init)=Some Qbb.journal_tail.
Proof. vm_compute;reflexivity. Qed.

Theorem Ye1x {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)(strlit "sk_buf")=Some(ValWord buf) /\
YaG(w2n buf+64)(globals t).
Proof.
intros M Base Site Run.
destruct(YgP _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start Ybk7 u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YAX Yc9R(proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u Ybk7 M Base(YeeD _ _)Here)
as(hp & H & _ & Lim & _).
change(evaluate(Seq Ybk7 Ybnj,u)=(Some(panSem.Return ret),last))in Body.
destruct(YaB Ybk7 Ybnj u last ret eq_refl Body)as(mid & A & Tail).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M At).
pose proof(YP _ _ _ _ A Mu)as Mm.
pose proof(proj1 Mu)as C.
unfold Ybk7,YbbW in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code u)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock u=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock u)))as[[r|]fin]eqn:Allocate;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdK st fin(n2w 64)v C eq_refl Allocate)
as(buf & AtHeap & Room & Bound & -> & Mem & Globals)end.
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord buf))in AtHeap;rewrite H in AtHeap;injection AtHeap as <-.
exists hp;split.
- change(FLOOKUP(globals last)sk_key=Some(ValWord hp));rewrite(Yao _ _ sk_alloc_callees(Ybnj,set_global sk_key(ValWord hp)(set_locals(locals u)fin)) (proj1 Mm) (eq_refl:keeps_key sk_key Qct.writer_family Ybnj=true)_ _ Tail).
change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))sk_key=Some(ValWord hp));rewrite FLOOKUP_UPDATE;reflexivity.
- refine(YabM _ _ Ybnj _ _ eq_refl Mm _ Tail(or_intror(ex_intro _ ret eq_refl))).
exists(Yaa hp(n2w 64));split.
+ change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 64))));rewrite FLOOKUP_UPDATE,Globals,FLOOKUP_UPDATE;reflexivity.
+ exact(conj(Room Lim)Bound).
Qed.
End Qfz.

Module QcCm.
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
Import Qat QaM QJ QaX.
Definition Ydff:=Yh guestFn_ssz_split_var_list.
Definition YbKC:=match Ydff with Seq _ q=>q|_=>panLang.Skip end.
Definition count_binding:=match YbKC with Seq _(Dec _ _ _(Seq _ b))=>b|_=>panLang.Skip end.
Definition count_body:=match count_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition YdoO:=match count_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition count_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "count")|_=>false end.
Definition Ylhh(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition result_pair:=panLang.RStruct[Var Local(strlit "arr");Var Local(strlit "count")]:exp 64.
Definition YfHK bound(ret:panSem.v 64):=exists a c,ret=panSem.RStruct[a;ValWord c] /\w2n c<bound.
Definition YdIl:=match YbKC with Seq _ q=>q|_=>panLang.Skip end.
Definition YjQh(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "first")|_=>false end.
Definition YeMb:=match YdIl with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YeMc:=match YdIl with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition YemN limit:=forall F(s:state 64 F)v,eval s YeMb=Some v ->
exists w,v=ValWord w /\w2n(word_lsr w 2)<limit.
Lemma YjNV {F}(s t:state 64 F)ret limit:YemN limit ->
evaluate(YbKC,s)=(Some(panSem.Return ret),t) -> YfHK limit ret.
Proof.
intros Limit E;assert(P0:prefix_target YjQh[]YbKC=Some YdIl)by reflexivity.
destruct(checked_prefix _ _ _ _ P0 _ _ _ _ _(reached_root _ _)E)as(q & fin0 & _ & _ & Enter).
destruct(returned_decl(strlit "first")One YeMb YeMc q fin0 ret Enter)as(raw & last0 & Raw & Tail & _).
destruct(Limit F q raw Raw)as(first & -> & Small).
assert(P:prefix_target count_mark[strlit "first"]YeMc=Some count_binding)by reflexivity.
destruct(checked_prefix _ _ _ _ P _ _ _ _ _(reached_root _ _)Tail)as(b & fin & _ & Kept & Dec).
assert(Fst:Ya b(strlit "first")first)by(unfold Ya;rewrite(Kept _(or_introl eq_refl));apply YaS).
destruct(returned_decl(strlit "count")One YdoO count_body b fin ret Dec)as(value & z & Read & Body & _).
cbn[YdoO count_binding YbKC Ydff Yh guestFn_ssz_split_var_list body eval]in Read;rewrite Fst in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Q:prefix_target Ylhh[strlit "count"]count_body=Some(panLang.Return result_pair))by reflexivity.
destruct(checked_prefix _ _ _ _ Q _ _ _ _ _(reached_root _ _)Body)as(u & last & _ & Slots & Last).
assert(Count:FLOOKUP(locals u)(strlit "count")=Some(ValWord(word_lsr first 2)))by(rewrite(Slots _(or_introl eq_refl));apply YaS).
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
cbn[result_pair eval extra.OPT_MMAP option_map]in Last;destruct(FLOOKUP(locals u)(strlit "arr"))as[a|];[|discriminate Last].
rewrite Count in Last;cbn[option.OPTION_BIND]in Last;destruct(_<=?_)in Last;[injection Last as <- _|discriminate].
exists a,(word_lsr first 2);auto.
Qed.
Theorem YlQA {F}(s t:state 64 F)ret limit:0<limit ->YemN limit ->
evaluate(Ydff,s)=(Some(panSem.Return ret),t) -> YfHK limit ret.
Proof.
intros Pos Bound E;change(evaluate(Seq(If(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)YbKC,s)=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0))))as[[[w]| | ]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip)in E;apply(YjNV _ _ _ _ Bound E)].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND]in E;destruct(_<=?_)in E;[injection E as <- _|discriminate].
exists(ValWord(n2w 0)),(n2w 0);split;[reflexivity|exact Pos].
Qed.
Import QWk.
Lemma YlQc:YemN(2^30).
Proof.
intros F s v E;destruct(installed_split_first F s v E)as(w & -> & Small).
exists w;split;[reflexivity|rewrite w2n_lsr;change(w2n w/4<1073741824);change(w2n w<4294967296)in Small;lia].
Qed.
End QcCm.

Module QbmQ.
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
Import Qat QaM QJ QaX.
Definition YkNo(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition YcKd:=match Yh guestFn_decode_bytes_list with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma Yfyu {F}(s t:state 64 F)value ret:
FLOOKUP(locals s)(strlit "r")=Some value ->
evaluate(YcKd,s)=(Some(panSem.Return ret),t) ->ret=value.
Proof.
intros R E.
assert(P:prefix_target YkNo[strlit "r"]YcKd=Some(panLang.Return(Var Local(strlit "r"))))by reflexivity.
destruct(checked_prefix _ _ _ _ P YcKd s s t ret(reached_root _ _)E)as(b & last & _ & Slots & Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite(Slots _(or_introl eq_refl)),R in Run;destruct(_<=?_)in Run;congruence.
Qed.
Lemma YgUu f ps body sh(vs:list(panSem.v 64))p ls rt :
FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(p,(ls,rt)) ->p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence. Qed.
Lemma YhSh {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists entry z:state 64 F,code entry=Yi /\evaluate(Yh guestFn_ssz_split_var_list,entry)=(Some(panSem.Return ret),z).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & _).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Yh guestFn_ssz_split_var_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(YgUu _ _ _ _ _ _ _ _ Fn Look)as Eq;subst b.
lazymatch type of Tail with evaluate(_,?bound)=_=>assert(V:FLOOKUP(locals bound)(strlit "r")=Some val)by(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(Yfyu bound last val ret V Tail)as -> end.
exists(set_locals ls(dec_clock s)),z;split;[exact C|exact Call].
Qed.
Import QcCm.
Theorem Yim9 {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists a n,ret=panSem.RStruct[a;ValWord(n2w n)] /\n<1073741824.
Proof.
intros C E;destruct(YhSh s t ret C E)as(entry & z & _ & Split).
destruct(YlQA entry z ret(2^30)eq_refl YlQc Split)as(a & c & -> & Small).
exists a,(w2n c);rewrite n2w_w2n;auto.
Qed.
End QbmQ.

Module QbFK.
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
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Ycly+(YI YaqK+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->
YbV s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(Yqr(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(Yze row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yav;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@Ye7 F Ycky YdqB db_result 2 eq_refl u o t0 h(YP _ en _ _ Pass M)).
Qed.
End QbFK.

Module Qa6z.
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
Definition witness_database_args off:=[YkL(strlit "si")off;YkL(strlit "si")(off+8)].


Import QcN.
Definition Ybdx key:=match find_binding key(Yh guestFn_run_attempt)with Some b=>b|None=>panLang.Skip end.
End Qa6z.

Module Qcp6.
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
Definition Yemv:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop(panLang.Return(Var Local(strlit "t")))).
Lemma YfL2:YaqK=DecCall(strlit "t")One(strlit "htab_new")[panLang.Const(n2w 32);Var Local(strlit "cap")]Yemv.
Proof. reflexivity. Qed.
Theorem YkNM {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a ret:
mapped s ->Y53 s tab keys nodes order cap 0 ->
Ya s(strlit "n")total ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(Yemv,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\Y53 t tab keys nodes order cap(w2n total).
Proof.
intros M Idx Nn T Base St Pad Out As Ap S P O Lo Room Cap Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b))as[[r|]u]eqn:Loop in SeqRun.
{ injection SeqRun as -> _;exact(False_rect _(YfQ row_loop eq_refl _ _ _ Loop)). }
assert(Slot:forall k w,k<>strlit "i" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Tb:Ya b(strlit "t")tab)by(apply Slot;[discriminate|exact T]).
destruct(YilG b u tab keys nodes order cap total base st pad out a M Idx
ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot(strlit "n")total ltac:(discriminate)Nn)Tb(Slot(strlit "slice_arr")base ltac:(discriminate)Base)St Pad Out As Ap S P O Lo Room Cap Loop)as(Mem & Final).
pose proof(Ybl(strlit "t")row_loop eq_refl b u None Loop Logic.I)as Fixed.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_)in SeqRun;[|discriminate];injection SeqRun as <- <-.
split;[reflexivity|];split;[exact Mem|].
apply(Ybp6 u _ tab keys nodes order cap(w2n total)Final);reflexivity.
Qed.
End Qcp6.

Module QcTO.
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
Import QfX QaJx.
Lemma capacity_test_value {F}(s:state 64 F)n cap:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->
2*n+2<dimword 64 ->
eval s Ybdz=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn[Ybdz YUo Yh guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64(if word_cmp Lower cap((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0))).
cbn[word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap <? 2*n+2);reflexivity.
Qed.
Theorem Yilz {F}(s t:state 64 F)n cap ceiling:Ya s(strlit "n")(n2w n) ->
Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->evaluate(YUo,s)=(None,t) ->
exists final,Ya t(strlit "cap")final /\2*n+2<=w2n final<=ceiling /\Ya t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max;remember(clock s)as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s cap -> Len Cap Hi Run;change(evaluate(While Ybdz(YbqO(strlit "cap")),s)=(None,t))in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit)in Run.
destruct(N.ltb_spec(w2n cap)(2*n+2))as[Small|Room].
- cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(YdsQ(dec_clock s)(strlit "cap")cap Cap)in Run.
eapply(IH(clock s-1)ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1)eq_refl);[apply Yav;[discriminate|exact Len]|apply YaS| |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
- injection Run as <-;exists cap;auto.
Qed.
End QcTO.

Module Qcf8.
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
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import Qdk.
Import Qfu QcD QkX QeQ QpO QhT Qpn Qhg QZ.
Import Qad QaI Qae QY.
Import Qa0 Qff QaSX QbWc Qbc Q3z QaL Qrn Qee QbY QtR.
Import Qbaw Qav QaoU.
Import Parameters.
Import Qf4 QPJ QcTO QaJx QfX QacU.
Lemma Yhqq {F}(s t:state 64 F)n:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")(n2w 4) ->n<1073741824 ->
evaluate(YUo,s)=(None,t) ->
exists cap,Ya t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296 /\Ya t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(Yilz s t n(n2w 4)4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia)ltac:(change(4<=4294967296);lia)ltac:(lia)E)as(w & Out & Bounds & Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.
Theorem YeK5 {F}(s t:state 64 F)tab n cap ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
Ya s(strlit "key_len")(n2w 32) ->Ya s(strlit "cap")(n2w cap) ->2*n+2<=cap<=4294967296 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\(exists keys nodes order,Y53 t tab keys nodes order cap 0) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H(Low & High)Al Key Cap Bounds E.
destruct(YfGx s t tab 32 32 cap ret M H Low High Al Key Cap ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia)eq_refl ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia)E)as(-> & keys & nodes & order & Lay & Header & Empty).
split;[reflexivity|];split;[exists keys,nodes,order;left;split;[reflexivity|exact(conj Empty(conj Lay Header))]|exact(Yafw s t tab _ M H High E)].
Qed.
End Qcf8.

Module QcCn.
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
Import Qcp6 Qcf8 QaTB Qat Qad Qae QZ QaoU Qa2 Qik QN QaY Qbd.
Theorem YkNN {F}(s t:state 64 F)tab cap total base st pad out a ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
Ya s(strlit "cap")(n2w cap) ->Ya s(strlit "n")total ->Ya s(strlit "slice_arr")base ->
2*w2n total+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(YaqK,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists keys nodes order,Y53 t tab keys nodes order cap(w2n total).
Proof.
intros M Hp Range Al Cp Nn Base Bounds St Pad Out As Ap S P O Lo Run.
rewrite YfL2 in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & v & mid & z & Args & Look & Call & Fill & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT. subst pc ls rt.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in * end.
destruct(YeK5 en mid tab(w2n total)cap v M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(Mid:mapped mid)by(exact(YP _ _ _ _ Call M)).
assert(IndexB:Y53 b tab keys nodes order cap 0)by(apply(Ybp6 mid b tab keys nodes order cap 0 Index);reflexivity).
assert(Slot:forall k w,k<>strlit "t" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(G:forall k,call_global_check k(preserves_key k 6)(Yh guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbD k _(Ybw k 6)_ K en mid _(proj1 M)Call). }
destruct(YkNM b z tab keys nodes order cap total base st pad out a ret Mid IndexB
(Slot(strlit "n")total ltac:(discriminate)Nn)ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot(strlit "slice_arr")base ltac:(discriminate)Base)
ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)
ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)
ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)As Ap S P O Lo(proj1 Bounds)
ltac:(change(cap<18446744073709551616);lia)Fill)as(Value & Saved & Final).
split;[exact Value|];split;[exact(eq_trans Saved(Old a Lo))|].
exists keys,nodes,order;apply(Ybp6 z _ tab keys nodes order cap(w2n total)Final);reflexivity.
Qed.
End QcCn.

Module QbIZ.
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
Import Qcp6 Qcf8 QaTB Qat Qad Qae QZ QaoU Qa2 Qik QN QaY Qbd.
Import QcCn QfX QaB Qag.
Theorem YkO6 {F}(s t:state 64 F)tab n base st pad out a ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
Ya s(strlit "n")(n2w n) ->n<1073741824 ->Ya s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(Yh guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists cap keys nodes order,
2*n+2<=cap<=4294967296 /\ Y53 t tab keys nodes order cap n.
Proof.
intros M Hp Range Al Nn Small Base St Pad Out As Ap S P O Lo Run.
change(evaluate(Dec(strlit "cap")One(panLang.Const(n2w 4))(Seq YUo YaqK),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in *.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YUo,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as -> _;exact(False_rect _(YfQ YUo eq_refl _ _ _ Loop)). }
rename Body into Tail.
assert(Slot:forall k w,k<>strlit "cap" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(Yhqq b mid n(Slot(strlit "n")_ ltac:(discriminate)Nn)
ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Loop)as(cap & Cp & Bounds & Count).
pose proof(Yf6(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YUo eq_refl b mid None(proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Size:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);reflexivity).
destruct(YkNN mid z tab cap(n2w n)base st pad out a ret(YP _ _ _ _ Loop M)
ltac:(unfold Yo;rewrite G;exact Hp)Range Al Cp Count
ltac:(unfold Ya;rewrite(Ybl(strlit "slice_arr")YUo eq_refl b mid None Loop Logic.I);exact(Slot(strlit "slice_arr")_ ltac:(discriminate)Base))
ltac:(rewrite Size;exact Bounds)ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)ltac:(rewrite G;exact Out)As Ap S P O Lo Tail)
as(V & Kept & keys & nodes & order & Idx).
split;[exact V|];split;[change(memory z a=memory s a);rewrite Kept,Mem;reflexivity|].
exists cap,keys,nodes,order;split;[exact Bounds|];rewrite Size in Idx.
apply(Ybp6 z _ tab keys nodes order cap n Idx);reflexivity.
Qed.
End QbIZ.

Module QbM5.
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
Theorem YgWf {F}(s t:state 64 F)si off n tab st pad out a p ls rt ret:
mapped s ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\memory t a=memory s a /\exists cap keys nodes order,2*n+2<=cap<=4294967296 /\Y53 t tab keys nodes order cap n.
Proof.
intros M Si Cell Small Hp Range Al St Pad Out As Ap S P O Lo(vs & Args & Look & Fuel)Run.
cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(YkL(strlit "si")off))as[arr|]eqn:A;[|discriminate Args].
destruct(Yhm _ _ _ A)as(base & ->).
destruct(eval s(YkL(strlit "si")(off+8)))as[v|]eqn:B;[|discriminate Args];injection Args as <-.
destruct(Yhm _ _ _ B)as(cnt & ->).
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w(off+8))Si)B)as Match.
change(Yj s si(off+8)=panSem.Word cnt)in Match;rewrite Cell in Match;injection Match as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst p ls rt.
lazymatch type of Run with evaluate(_,?entry)=_=>set(en:=entry)in * end.
exact(YkO6 en t tab n base st pad out a ret M Hp Range Al eq_refl Small eq_refl St Pad Out As Ap S P O Lo Run).
Qed.
End QbM5.

Module Qa6A.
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
Definition YilB:=List.fold_left Yp4(List.map strlit
["memzero";"keccak_f1600";"keccak_absorb_block";"keccak256"])Ybz0.
Lemma YfL7 {F}(s t:state 64 F)low ret:
mapped s ->YaG low(globals s) ->evaluate(Yh guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
YaG low(globals t).
Proof.
intros M Floor Run;refine(Yp8 _(Ytr low)YilB _
(Yh guestFn_nodedb_build)_ s t _ M Floor Run Logic.I).
- exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)_ _(Yd1o low)).
- vm_compute;reflexivity.
Qed.
Definition YtY {F}(s:state 64 F)low st pad out:=
Y7 s /\YaG low(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out).
Theorem YdqG {F}(s t:state 64 F)low st pad out args p ls rt ret key:
mapped s ->YtY s low st pad out ->
QJ.entry_call s(strlit "nodedb_build")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YtY(set_var key ret(set_locals(locals s)t))low st pad out.
Proof.
intros M(A & Floor & St & Pad & Out) (vs & Args & L & _)Run.
rewrite(proj1 M)in L;pose proof(YfL6 vs p ls rt L(dec_clock s)t ret M A Run)as At.
pose proof L as D;unfold lookup_code in D;rewrite(proj2(proj2 database_declarations))in D;destruct(_ && _)%bool in D;[|discriminate D].
injection D as P _ _;subst p.
assert(G:forall k,call_global_check k(preserves_key k 6)(Yh guestFn_nodedb_build)=true ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbD k _(Ybw k 6)_ K(set_locals ls(dec_clock s))t _(proj1 M)Run). }
split;[exact At|];split;[exact(YfL7(set_locals ls(dec_clock s))t low ret M Floor Run)|].
cbn[set_var set_locals globals].
rewrite(G(strlit "keccak_st")eq_refl),(G(strlit "keccak_pad")eq_refl),(G(strlit "mpt_hash_scratch")eq_refl);auto.
Qed.
End Qa6A.

Module QbM6.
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
Theorem YbFf {F}(s t:state 64 F)si off n low high st pad out key p ls rt ret:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->
Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
let b:=set_var key ret(set_locals(locals s)t)in
mapped b /\YtY b high st pad out /\
(forall a,low<=w2n a ->w2n a+8<=high ->memory b a=memory s a) /\
(forall k,k<>key ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
Proof.
intros M W Si V Small As Ap S P O Site Run b.
split;[exact(YP _ _ _ _ Run M)|].
split;[exact(YdqG s t high st pad out _ p ls rt ret key M W Site Run)|].
split.
- intros a L H;destruct W as((tab & fp & sp & (Hp & _) & Base & Limit & A & B & C & Al & _) & (hp & Ptr & End & Cap) & St & Pad & Out).
rewrite Hp in Ptr;injection Ptr as <-;apply aligned_iff in Al.
exact(proj1(proj2(YgWf s t si off n tab st pad out a p ls rt ret M Si V Small Hp
(conj Base Cap)Al St Pad Out As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Site Run))).
- intros k Ne;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QbM6.

Module QfK.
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
Definition Ybpj:=match Ybdx(strlit "codedb")with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example database_bindings_shape:Ybdx(strlit "nodedb")=
DecCall(strlit "nodedb")One(strlit "nodedb_build")(witness_database_args 40)
(DecCall(strlit "codedb")One(strlit "nodedb_build")(witness_database_args 56)Ybpj).
Proof. reflexivity. Qed.
End QfK.

Module QaMJ.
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
Import Qgt QbY Qa0.
Definition YdIp {F}(p:prog 64):=forall(s t:state 64 F)(a:word 64)ret,mapped s ->
YaG(w2n a+8)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YdhJ {F} key size p:key<>strlit "heap_ptr" ->size<dimword 64 ->
@Ybrz F key p ->@YdIp F(Seq(Yk2 key size)p).
Proof.
intros NotHeap Small Tail s t a ret M Floor E;destruct(YaB(Yk2 key size)p s t ret eq_refl E)as(u & Do & End).
destruct Floor as(hp & Hp & Low & Hi).
destruct(Yr6 s u key size hp(proj1 M)Hp Hi Small Do)as(Room & High & Al & G).
assert(New:YaG(w2n a+8)(globals u)).
{ exists(Yaa hp(n2w size));split;[rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence|lia]. }
rewrite(Tail u t a hp ret(YP _ _ _ _ Do M)New
ltac:(rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence)Low Hi End).
exact(YcHm Global key(strlit "alloc")_(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp(conj Low Hi)))Do).
Qed.
Lemma YjQt {F} key p:@YdIp F p ->@Ybrz F key p.
Proof. intros Tail s t a ptr ret M F0 K L Hi E;exact(Tail s t a ret M F0 E). Qed.
Lemma YhJM {F} key name sh args p:
call_global_check key(preserves_key key 6)(Yh guestFn_htab_new)=true ->
@Ybrz F key p ->@Ybrz F key(DecCall name sh(strlit "htab_new")args p).
Proof.
intros Check Tail s t a ptr ret M Floor K L Hi Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & tab & z & y & _ & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as P _ _;subst pc.
set(en:=set_locals ls(dec_clock s))in *;set(b:=set_var name tab(set_locals(locals s)z))in *.
pose proof(YabM en z(Yh guestFn_htab_new)_(w2n a+8)eq_refl M Floor Call(or_intror(ex_intro _ _ eq_refl)))as Fz.
pose proof(YbD key _(Ybw key 6)_ Check en z _(proj1 M)Call)as G.
change(memory y a=memory s a);rewrite(Tail b y a ptr ret(YP _ en _ _ Call M)Fz
ltac:(change(FLOOKUP(globals z)key=Some(ValWord ptr));rewrite G;exact K)L Hi Body).
destruct Floor as(hp & Hp & Below & Cap);exact(Yafw en z hp _ M Hp Cap Call a Below).
Qed.
Definition root_binding:=match Yh guestFn_state_init with Seq _(Seq _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition YbmR:=match root_binding with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example world_state_unchanged_by_tables:List.forallb(entry_ok(strlit "ws")YQr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlRV {F}:@Ybrz F(strlit "ws")YbmR.
Proof.
unfold YbmR,root_binding,Yh;cbn[guestFn_state_init body].
apply Yetb;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply YbYX;reflexivity|].
apply YhJM;[reflexivity|].
apply Yetb;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply YbYX;reflexivity|].
apply YjQt;apply(YdhJ(strlit "bs")80 YAa);[discriminate|reflexivity|exact YdjY].
Qed.
End QaMJ.

Module Qcp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Import Qi3 QbvJ.
Import QbVZ QbqF.
Import QfZ QhD QaC Qbc.
Import lemmas.

Definition YeBt : prog 64 :=
DecCall(strlit "h")One(strlit "alloc") [panLang.Const(n2w 32)]
(Seq(copy_call(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)))
(panLang.Store(increment(strlit "nd") (n2w 24)) (Var Local(strlit "h")))).



Lemma YjgI {F} (s t:state 64 F)hp fp sp root a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "nd")root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(YeBt,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite(proj1 M)in L.
destruct(YAB(n2w 32)pc ls rt(dec_clock s)z hp fp sp v(proj1 M)P O L Run)
as(-> & Room & Pt & Ot & Mem).
destruct(Ya3 _ _ _ _ Body)as(mid & Copy & Store).
set(start:=set_var(strlit "h") (ValWord hp) (set_locals(locals s)z))in *.
assert(H:Ya start(strlit "h")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=Yi)by exact(proj1(YP _ _ _ _ Run M)).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
destruct(copy_call_range start mid(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32))hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yaa hp(n2w 32)));lia)Copy)as(Loc & Preserve).
assert(R':Ya mid(strlit "nd")root)by(unfold Ya;rewrite Loc;exact R).
assert(H':Ya mid(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbE mid u _(Var Local(strlit "h"))_ _(Ybc _ _ _ _ R')H' Store)as(_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by(left;exact Below).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qcp7.

Module QcCo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Import Qi3 QbvJ.
Lemma YjKc {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->YbOs s(Yh guestFn__decode_witness_node_mpt)a(memory s a).
Proof.
intros M P O Fit Away v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & T & ->).
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply YLD in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(YlPj entry hp fp sp a M P O Fit Away _ _ Run)end.
Qed.

Lemma YlP9 {F} (s t:state 64 F)hp fp sp v a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit Away.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(YjKc entry hp fp sp a M Ptr Ord Fit Away _ _ Run)as Kept end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YP _ _ _ _ Run M))in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YLD in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End QcCo.

Module Qbjp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Import Qi3 QbvJ.
Import QbVZ QbqF.
Import Qcp7 QaHO QcCo QaD0.
Definition Ybb7 : prog 64 := If(Cmp NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)))YeBt panLang.Skip.
Lemma YhS2 {F} (s t:state 64 F)hp fp sp root a v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "nd")root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(Seq Ybb7(panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall(u z:state 64 F)w,evaluate(Ybb7,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(Yih Ybb7 eq_refl _ _ _ R). }
destruct(Ydl _ _ _ _ _ Fall E)as(mid & Prefix & Ret).
apply YLD in Ret;subst t;change(memory mid a=memory s a).
unfold Ybb7 in Prefix;rewrite evaluate_eqn in Prefix;cbn[evaluate_body]in Prefix.
destruct(eval s _)as[[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(YjgI s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem Ycwy {F} (s t:state 64 F)hp fp sp v a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M P O E Fit Away.
assert(Low:w2n a<w2n fp)by(destruct O as(_ & A & B & _);lia).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite(proj1 M)in L.
assert(Pre:QsL.framed s(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(Yb3C _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y12 _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj1(proj2(proj2(proj2 Post)))))a Low).
- destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(Ya3v _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ya8 _ _ _ _ _ _ _ _ Decode)as(vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(Yan1:=entry)in R2 end.
pose proof(YlP9 Yan1 parsed hp fp sp nd a M1 P1 O1 R2 Fit Away)as Keep.
destruct(YhqT Yan1 parsed hp fp sp nd a M1 P1 O1 R2 Fit Away)as(root & next & -> & Other & H & Rise).
destruct(Ydfd Yan1 parsed hp fp sp _ M1 P1 O1 R2)as(h & Pt & Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Nd:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YhS2 start u2 h fp sp root a v(YP _ _ _ _ R2 M1)Pt Ot Nd ltac:(lia)Other Cache)as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(proj2(proj2 Below)a Low).
Qed.


Import lemmas.
End Qbjp.

Module QbhC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Import Qi3 QbvJ.
Import QbVZ QbqF.
Import Qcp7 QaHO QcCo QaD0.
Import Qbjp Qlm QaS Qb7V QbP QdK QZ Qad.
Theorem YaYr {F} (s t:state 64 F)hp fp sp v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
YaG(w2n hp)(globals t).
Proof.
intros M P O E.
assert(Fit:w2n(n2w 0:word 64)+8<=w2n hp)by(destruct O as(L & _);change(2701131776<=w2n hp)in L;change(8<=w2n hp);lia).
assert(Away:(n2w 0:word 64)<>(n2w 0+n2w 24)%w)by discriminate.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite(proj1 M)in L.
assert(Pre:QsL.framed s(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(Yb3C _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y12 _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _ <-.
destruct Post as(_ & Os & (Hz & _) & _);exists hp;split;[exact Hz|destruct Os as(_ & Cap & _);split;[lia|exact Cap]].
- destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(Ya3v _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ya8 _ _ _ _ _ _ _ _ Decode)as(vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(Yan1:=entry)in R2 end.
destruct(YhqT Yan1 parsed hp fp sp nd(n2w 0)M1 P1 O1 R2 Fit Away)as(root & next & -> & Other & H & Rise).
destruct(Ydfd Yan1 parsed hp fp sp _ M1 P1 O1 R2)as(h & Pt & Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Floor:YaG(w2n hp)(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_ & Cap & _);split;[exact Rise|exact Cap]]. }
exact(YabM start u2(Seq Ybb7(panLang.Return(Var Local(strlit "nd"))))_(w2n hp)eq_refl(YP _ Yan1 _ _ R2 M1)Floor Cache(or_intror(ex_intro _ _ eq_refl))).
Qed.
End QbhC.

Module Qmd.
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
Import Qgt QbY Qa0.
Import QaMJ Qbjp QbhC Qaw QaJ Q9K Qax QbFm Qbd.
Definition Yd57 {F}(p:prog 64):=forall(s t:state 64 F)a ptr ret,mapped s ->Y7 s ->
sourceBase<=w2n a ->YaG(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Example decoder_keeps_ws:
List.forallb(entry_ok(strlit "ws")Ynx)(functions guestAst)=true /\
keeps_key(strlit "ws")Ynx(Yh guestFn_decode_witness_to_mpt)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yina {F}:@Yd57 F root_binding.
Proof.
intros s t a ptr ret M(hp & fp & sp & P & O)Base Floor Ws L Hi Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & mid & z & _ & Look & Call & Body & ->).
assert(D:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in * end.
lazymatch type of Body with evaluate(_,?zz)=_=>set(b:=zz)in * end.
destruct Floor as(h & H & Fit & Cap);rewrite(proj1 P)in H;injection H as <-.
destruct(YaYr en mid hp fp sp v M P O Call)as(next & Hn & Ge & Top).
assert(Not:a<>(n2w 0+n2w 24)%w)by(intro Eq;rewrite Eq in Base;change(2701131776<=24)in Base;lia).
pose proof(Ycwy en mid hp fp sp v a M P O Call Fit Not)as Saved.
destruct decoder_keeps_ws as(Closed & Check).
pose proof(Yao _ _ Closed(_,en) (proj1 M)Check _ _ Call)as G.
change(memory z a=memory s a);rewrite(YlRV b z a ptr ret(YP _ en _ _ Call M)
ltac:(exists next;split;[exact Hn|lia])ltac:(change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ptr));rewrite G;exact Ws)L Hi Body);exact Saved.
Qed.
Lemma YlRK {F} w e tail:w2n w<128 ->@Yd57 F tail ->
@Yd57 F(Seq(Store(YUA(strlit "ws")w)e)tail).
Proof.
intros Small Next s t a ptr ret M A Base Floor Ws L Hi E.
set(h:=Store(YUA(strlit "ws")w)e)in *.
destruct(YaB h tail s t ret eq_refl E)as(u & Put & End).
destruct(Ybi _ _ _ _ Put)as(_ & G).
assert(Au:Y7 u)by(destruct A as(hp & fp & sp & P & Ord);exists hp,fp,sp;split;[unfold YaL;rewrite G;exact P|exact Ord]).
rewrite(Next u t a ptr ret(YP _ _ _ _ Put M)Au Base ltac:(rewrite G;exact Floor)ltac:(rewrite G;exact Ws)L Hi End).
exact(YbYX(strlit "ws")w e Small s u a ptr M Floor Ws L Hi Put).
Qed.
Theorem YhaJ {F}(s t:state 64 F)a ret:
mapped s ->Y7 s ->sourceBase<=w2n a ->YaG(w2n a+8)(globals s) ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M A Base Floor Run.
destruct(YaB(Yk2(strlit "ws")40)_ s t ret eq_refl Run)as(u & Alloc & Tail).
destruct Floor as(hp & Hp & Low & Hi).
destruct(Yr6 s u _ 40 hp(proj1 M)Hp Hi eq_refl Alloc)as(Room & High & Al & G).
assert(Au:Y7 u)by(exact(Yeae s u M A Alloc)).
assert(Next:@Yd57 F(Seq(Store(YUA(strlit "ws")(n2w 0))(Var Local(strlit "nodedb")))
(Seq(Store(YUA(strlit "ws")(n2w 8))(Var Local(strlit "state_root")))
(Seq(Store(YUA(strlit "ws")(n2w 16))(Var Local(strlit "codedb")))root_binding))))by(repeat apply YlRK;try reflexivity;exact Yina).
rewrite(Next u t a hp ret(YP _ _ _ _ Alloc M)Au Base ltac:(exists(Yaa hp(n2w 40));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|lia])
ltac:(rewrite G,!FLOOKUP_UPDATE;reflexivity)Low Hi Tail).
exact(YcHm Global(strlit "ws")(strlit "alloc")_(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp(conj Low Hi)))Alloc).
Qed.
End Qmd.

Module QbyI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpi QKj QdW Qawg Qgg QnX QaM QJ QN QU QT Qak QaF Qap Qa7 QaX QZ QaJ QaC Qlu QQ QgB Qks QbF QY Qmo QAz Qav QgZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbYU {F} g tag e(s t:state 64 F):
evaluate(If g(Raise tag e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|vs|nm vs]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|congruence].
destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.

Definition YbVW:=match Yh guestFn_start_child with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end.
Definition Yb4P:prog 64:=panLang.Call(Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Definition YaGe:=Seq YbVW(Seq panLang.Skip(Seq Yb4P Ymh)).



Import QcW Qmo.
End QbyI.

Module Quv.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Q21.
Import Qag.
Fixpoint is_raise_guard(p:prog 64):bool:=match p with
|panLang.Skip|Raise _ _=>true|If _ l r=>is_raise_guard l && is_raise_guard r|_=>false end.
Lemma Yb7B {F} p:is_raise_guard p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->completed r ->r=None /\t=s.
Proof.
induction p;cbn[is_raise_guard];intros H st t r E Good;try discriminate H.
- rewrite evaluate_eqn in E;injection E as <- <-;auto.
- apply andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad].
destruct(negb _);[exact(IHp1 A _ _ _ E Good)|exact(IHp2 B _ _ _ E Good)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval st e);try destruct(_ && _)%bool;injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad.
Qed.
Lemma Yhzv {F} p q(s t:state 64 F)ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(q,s)=(Some(panSem.Return ret),t).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:Body.
- injection E as -> ->;destruct(Yb7B p H _ _ _ Body(or_intror(ex_intro _ ret eq_refl)))as(Bad & _);discriminate.
- destruct(Yb7B p H _ _ _ Body(or_introl eq_refl))as(_ & ->);exact E.
Qed.
Lemma YaQC {F} p q(s t:state 64 F)ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(None,s).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:B.
- injection E as -> ->;destruct(Yb7B p H _ _ _ B(or_intror(ex_intro _ ret eq_refl)))as(Bad & _);discriminate.
- destruct(Yb7B p H _ _ _ B(or_introl eq_refl))as(_ & ->);reflexivity.
Qed.
Definition YbWS:=match Yh guestFn_create_finish with
|Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
End Quv.

Module Qbjq.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY QbyI Qak Quv QnN.


Definition payload_gas_suffix := match headers_after with
|Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F)p u:
code s=Yi -> excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u -> transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.












Lemma guard_zero_on_fallthrough {F} g tag arg(s t:state 64 F):
evaluate(If g(Raise tag arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_ && _)%bool;discriminate E.
Qed.
End Qbjq.

Module QBC.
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
Import QacU Qad Qae QaS Qlm QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Import Qgt QbY Qa0.
Import QaMJ Qbjp QbhC Qaw QaJ Q9K Qax QbFm Qbd.
Import Qab Qmd Qb7V QaM Qe7 Qci Qbu Qag QJ QbP.
Definition YcwA(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition YfvR(f:funname):=YdYA f ||YdWR f.
Lemma YbUN {F}:@YMP F YfvR.
Proof. intros f H;unfold YfvR in H;apply orb_true_iff in H as[V|V];[exact(Yg9s f V)|exact(YcaL f V)]. Qed.
Theorem YhaH {F}(s t:state 64 F)low ret:
mapped s ->Y7 s ->YaG low(globals s) ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
Y7 t /\YaG low(globals t).
Proof.
intros M A Floor Run;split.
- exact(YvL _ YbUN(Yh guestFn_state_init)ltac:(vm_compute;reflexivity)s t _ M A Run Logic.I).
- set(root:=Yh guestFn_state_init)in *.
assert(Q:prefix_target YcwA[]root=Some root_binding)by reflexivity.
destruct(YgP _ _ _ _ Q root s s t ret(reached_root _ _)Run)as(b & last & Trace & Site & Loc & E).
destruct(YfW _ _ _ _ _ Trace)as(pre & Cut & Data).
set(prefix:=before_mark YcwA root)in *.
pose proof(YabM s pre prefix _ low ltac:(vm_compute;reflexivity)M Floor Cut(or_introl eq_refl))as F0.
pose proof(YvL _ YcaL prefix ltac:(vm_compute;reflexivity)s pre _ M A Cut Logic.I)as Ap.
pose proof(f_equal snd Data)as G;change(globals pre=globals b)in G.
destruct Ap as(hp & fp & sp & Ptr & Ord);unfold YaL in Ptr;rewrite G in Ptr,F0.
destruct F0 as(h & H & Bound & Cap);rewrite(proj1 Ptr)in H;injection H as <-.
destruct(YrI _ _ _ _ _ Trace _ _ E)as(z & Whole & Keep);rewrite Run in Whole;injection Whole as <-.
pose proof(f_equal snd Keep)as EndG;change(globals t=globals last)in EndG;rewrite EndG.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & mid & end_ & _ & Look & Call & Body & ->).
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(D:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in * end.
destruct(YaYr en mid hp fp sp v Mb Ptr Ord Call)as(h & Hp & Lo & Top).
lazymatch type of Body with evaluate(_,?st)=_=>set(b1:=st)in * end.
assert(Available:YaG low(globals b1))by(exists h;split;[exact Hp|lia]).
exact(YabM b1 end_ YbmR _ low ltac:(vm_compute;reflexivity) (YP _ en _ _ Call Mb)Available Body(or_intror(ex_intro _ _ eq_refl))).
Qed.
End QBC.

Module Qfj.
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
Definition YaFi:=match Ybpj with Seq _ q=>q|_=>panLang.Skip end.
Definition YH4:=[Var Local(strlit "nodedb");YkL(strlit "parent")32;Var Local(strlit "codedb")].
Example state_setup_shape:Ybpj=Seq(discard "state_init" YH4)YaFi.
Proof. reflexivity. Qed.
Import QBC.
End Qfj.

Module Qc0.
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
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Example initialized_tail_parent:Ypz Yd6 YcT5.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example initialize_then_tail_shape:
YcT5=Seq(Call(Some(None,None))(strlit "state_init")YH4)Yec.
Proof. reflexivity. Qed.
Lemma YkY {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Local Opaque Yec YcT5 Yi evaluate.
End Qc0.

Module QdD.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YMe {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists base stop,88<=w2n base /\ w2n(Yaa base(n2w 72))=w2n base+72 /\ FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
Yo t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n Yy /\
records_in_order t base(Yaa base(n2w 72))stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s Qc1.fresh_tx_call M B eq_refl Site)as(base & Ptr & Low & Fit & Al).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcSU st u base v Ms Ptr(conj Low Fit)Exec)as(Ts & stop & H & A & R & Rows)end.
exists base,stop;split;[unfold sourceBase in Low;lia|split].
- change 72 with(8*9);apply YbTD;[apply aligned_w2n in Al;exact Al|change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia].
- split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(YbNz u(set_locals(locals s)u)_ _ _ _ eq_refl Rows).
Qed.

Lemma YaCE {F}(s:state 64 F)owner lo hi rows row:
List.In row rows -> records_in_order s owner lo hi rows ->
exists tab stop,w2n lo<=w2n tab /\YzJ s owner tab stop row /\w2n stop<=w2n hi.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Mem Rows;[contradiction|].
destruct Rows as(tab & stop & L & Table & End & More).
destruct Mem as[<-|InTail];[exists tab,stop;auto|].
destruct(IH stop InTail More)as(q & last & Next & Own & Bound).
destruct Table as(_ & Size & _);exists q,last;split;[lia|auto].
Qed.
End QdD.

Module Qir.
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
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QbD Qdb QaZ Qn4 Qdy QdD QaT QbB.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YkT:=local_tail Y2q.
Definition YFr:=spine_route YKZ YkT.
Example system_prefix_to_out:unique_route(seq_second::binding_tail::YFr)YKZ system_body Yg0.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiGQ {F}(ex ef:state 64 F)target ev:
code ex=Yi ->Ya ex(strlit "addr")target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
exists mark done_,Ya mark(strlit "addr")target /\Yl mark=Yl ex /\
evaluate(YdR 8 "addr",mark)=(None,done_) /\
exists result value,evaluate(Ymp(Yh guestFn_get_account_optional),done_)=(Some(panSem.Return value),result).
Proof.
intros Cex A Call.
assert(Get:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Opt:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail(Yh guestFn_ext_code_of)),ex)=(Some(panSem.Return ev),ef))in Call.
destruct(Yhll ex ef _ _ _ _ _ _ _ target ev ltac:(rewrite Cex;exact Get)A Call)
as(get & gf & gv & B & G & Call2).
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return gv),gf))in Call2.
assert(Cget:code get=Yi)by(change(code(Yl get)=Yi);rewrite G;exact Cex).
destruct(Yhll get gf _ _ _ _ _ _ _ target gv ltac:(rewrite Cget;exact Opt)B Call2)
as(mark & fin & rv & K & Entry & Body).
rewrite(proj1 installed_account_marks)in Body.
destruct(YaB(YdR 8 "addr")_ _ _ _ eq_refl Body)as(done_ & Mark & Tail).
exists mark,done_;split;[exact K|split;[now rewrite Entry,G|split;[exact Mark|eauto]]].
Qed.

Theorem Yc3T {F}(start wrapper:state 64 F):
code start=Yi ->reached QG.entry_call start Yg0 wrapper ->
exists sys mid ex ef target ev mark after,
reached QG.entry_call start system_body sys /\follows_route(seq_second::binding_tail::YFr)system_body sys Yg0 wrapper /\evaluate(Qn4.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid /\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target /\Ya mark(strlit "addr")target /\Yl mark=Yl mid /\evaluate(YdR 8 "addr",mark)=(None,after) /\
exists result value,evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result).
Proof.
intros C Site;destruct(Ye9 _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YFr)
(Seq Qn4.fresh_tx_call Y2q)sys Yg0 wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YkT)
mid YkT z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye4 target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
destruct(YiGQ entry fin target v Cm eq_refl E)as(mark & after & K & Same & Mark & Tail);
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(YcW sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;assumption.
Qed.
End Qir.

Module Qcp.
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
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qn4 QWF Qs5.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import QlY Qam.
Definition block_lookup_tail:=Ymp pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
End Qcp.

Module Qx0.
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
Lemma YaMv name: name=strlit "ts" \/name=strlit "bs" ->
forallb(Qah.entry_ok name setter_member)(functions guestAst)=true /\
keeps_key name setter_member(Yh guestFn_record_pre_state_read)=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Theorem YjZp {F}(s t:state 64 F)owner tab heap key ret owns:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->Yaj s owner 72 tab ->Ya s(strlit "addr")key ->
YHO s heap tab 20 24(Yvl owns tab 24) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,Yct key 20 a ->exists base bytes,owns base bytes /\YA base bytes a) ->
w2n key+20<=dimword 64 ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n Yy /\YHO t stop tab 20 24(Yvl owns tab 24)) /\
(forall name,name=strlit "ts" \/name=strlit "bs" ->FLOOKUP(globals t)name=FLOOKUP(globals s)name) /\
forall base bytes a,owns base bytes ->YA base bytes a ->memory t a=memory s a.
Proof.
intros M Bs Slot Key Owned Ranges Query Fit Hp Al Limit Tab Run.
destruct(Yoj s t owner tab ret(proj1 M)Bs Slot Run)as(en & fin & v & actual & Entry & Exit & A & T & K & V & Body).
unfold Ya in Key,A;rewrite Key in A;injection A as <-.
assert(Start:mapped en /\Yo en heap /\YHO en heap tab 20 24(Yvl owns tab 24)).
{ change(mapped(Yl en) /\Yo(Yl en)heap /\YHO(Yl en)heap tab 20 24(Yvl owns tab 24));rewrite Entry;auto. }
destruct Start as(Me & H & In).
destruct(YcpJ en fin tab heap key(n2w 1)v 20 24 3 owns In Ranges Query Fit H Al Limit Tab ltac:(unfold YkQ;lia)eq_refl Me T K V Body)as(Post & Keep).
split.
- destruct Post as(stop & Ptr & Align & Growth & Table);exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Growth|change(YHO(Yl t)stop tab 20 24(Yvl owns tab 24));rewrite Exit;exact Table]]].
- split.
+ intros name N;destruct(YaMv name N)as(Closed & Safe);exact(Yao name setter_member Closed(Yh guestFn_record_pre_state_read,s) (proj1 M)Safe _ _ Run).
+ intros b n a Seg Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Keep b n a Seg Cell).
Qed.

Lemma YgHD {F}(s t:state 64 F)owner tab stop row(heap:word 64) (owns:word 64 ->N ->Prop):
memaddrs t=memaddrs s -> YzJ s owner tab stop row ->record_offset row+8<=72 ->
owns owner 72 ->owns tab 88 ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall base bytes a,owns base bytes ->YA base bytes a ->memory t a=memory s a) ->
YzJ t owner tab stop row.
Proof.
intros Dom(Slot & Fit & Empty)Small Own Header Ranges Keep.
destruct(Ranges _ _ Own)as(_ & _ & Bound);destruct(Ranges _ _ Header)as(_ & _ & BoundTab).
split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite(Keep owner 72 _ Own);[exact(proj2 Slot)|unfold YA;rewrite Yq by(pose proof(w2n_lt heap);lia);lia]]|split;[exact Fit|]].
apply(YMd s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Sm;unfold Yj;apply(Keep tab 88 _ Header);unfold YA;rewrite Yq by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qx0.

Module Qbjr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import Qq2.
Section Target.
Variable ptr:word 64.
Variable pos:N.
Hypothesis Pos:pos+8<=176.
Definition target_fact {F}(paid:bool)(s:state 64 F)msg:=mapped s /\Ya s(strlit "m")msg /\Yra s msg /\ Ya s(strlit "target")ptr /\
(paid=true ->Yj s msg pos=panSem.Word ptr).
Definition target_phase {F} paid ds p:=forall(s last:state 64 F)msg,target_fact paid s msg ->
follows_route ds p s Yg0 last ->target_fact true last msg.
Definition target_effect {F} paid next p:=forall(s t:state 64 F)msg,target_fact paid s msg ->evaluate(p,s)=(None,t) ->target_fact next t msg.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg pos=panSem.Word ptr) ->target_fact next t msg.
Proof.
intros(Map & M & Region & Target & _)W Keep;destruct(Ybi _ _ _ _ W)as(L & G).
split;[eapply YP;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(Yad4 s t msg G Region)|split;[unfold Ya;rewrite L;exact Target|exact Keep]]]].
Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply target_written;[exact H|exact W|discriminate]. Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w pos))(Var Local(strlit "target"))).
Proof.
intros s t msg H W;eapply target_written;[exact H|exact W|intro _H].
exact(proj1(proj2(YbE _ _ _ _ _ _(Ybc _ _ _ _(proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "target"))=Some(ValWord ptr))W))).
Qed.
Lemma later_target_store {F} off e:pos<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply target_written;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas).
specialize(Gas eq_refl);unfold Yj in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(Ysh s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybc _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma target_end {F}:@target_phase F true[]Yg0.
Proof. intros s last msg H(_ & <-);exact H. Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>Yh guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg(Map & M & (hp & fp & sp & Ptr & Ord & End) & Target & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(YbKx _ _ _ _ _ _ _(msg+n2w pos)%w L Map B))as Frame;
pose proof(YP _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Target]|].
intro _H;unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

End Target.
Ltac install_target_field :=

repeat first[apply target_end|
eapply target_sequence;[discriminate|first[apply target_write|apply before_target_store|apply later_target_store;first[split;reflexivity|apply N.leb_le;reflexivity]|apply target_skip]|]|
eapply target_table;[apply N.leb_le;reflexivity|discriminate|discriminate|discriminate| ]] .

Lemma Ygcl {F} ptr : @target_phase ptr 24 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
Lemma YjgV {F} ptr : @target_phase ptr 104 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
End Qbjr.

Module QzS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import Qq2.
Import Qbjr.
Section Target.
Variable ptr:word 64.
Definition target_fact {F}:= @Qbjr.target_fact ptr 24 F.
Definition target_phase {F}:= @Qbjr.target_phase ptr 24 F.
Definition target_effect {F}:= @Qbjr.target_effect ptr 24 F.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid(seq_second::ds)(Seq a b).
Proof. apply Qbjr.target_sequence;try(apply N.leb_le;reflexivity). Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg 24=panSem.Word ptr) ->target_fact next t msg.
Proof. apply Qbjr.target_written;try(apply N.leb_le;reflexivity). Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. apply Qbjr.before_target_store;try(apply N.leb_le;reflexivity). Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w 24))(Var Local(strlit "target"))).
Proof. apply Qbjr.target_write;try(apply N.leb_le;reflexivity). Qed.
Lemma later_target_store {F} off e:24<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof. apply Qbjr.later_target_store;try(apply N.leb_le;reflexivity). Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. apply Qbjr.target_skip;try(apply N.leb_le;reflexivity). Qed.
Lemma target_end {F}:@target_phase F true[]Yg0.
Proof. apply Qbjr.target_end;try(apply N.leb_le;reflexivity). Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>Yh guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof. apply Qbjr.target_table;try(apply N.leb_le;reflexivity). Qed.

Lemma Ygcs {F}:@target_phase F false system_field_steps system_fields.
Proof. apply Qbjr.Ygcl. Qed.
End Target.
End QzS.

Module QbFL.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qhj Qac QJ QaM.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint init_falls_through(p:prog 64):bool:=match p with
|Seq a b=>init_falls_through a && init_falls_through b|While _ b=>init_falls_through b
|StoreByte _ _=>true|_=>all_returns(fun _=>false)p end.
Lemma Yja5 {F} p:init_falls_through p=true ->@Yabt F(fun _=>False)p.
Proof.
induction p;try solve[intro H;lazymatch goal with |- Yabt _ ?q=>exact(@YK8 F(fun _=>false)(fun _=>False)ltac:(intros x K;discriminate K)q H)end].
- intros _ st0 t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate.
- cbn[init_falls_through];intros H s t v E;apply andb_true_iff in H as(A & B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]u]eqn:R;[injection E as -> ->;exact(IHp1 A s t v R)|exact(IHp2 B u t v E)].
- intro H;exact(YaSJ _ _ _(IHp H)).
Qed.
Fixpoint initializer_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if init_falls_through a then initializer_target mark b else None
|Dec _ _ _ b=>initializer_target mark b|_=>None end.
Theorem Ya5j {F} mark p target:initializer_target mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st t ret At Run;cbn[initializer_target]in Check;
match type of Check with context[if ?x then _ else _]=>destruct x eqn:Marked end;
try solve[injection Check as <-;exists st,t;split;[apply at_mark;exact Marked|auto]|discriminate Check].
- pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as -> _.
destruct(IHp Check root start _ z ret(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V Shape))Body)as(u & last & Path & R & B).
exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(init_falls_through p1)eqn:A;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]v]eqn:E;[injection Run as -> ->;exfalso;exact(Yja5 p1 A st t ret E)|].
destruct(IHp2 Check root start v t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Run)as(u & last & Path & R & B).
exists u,last;split;[eapply after_seq;eassumption|auto].
Qed.
End QbFL.

Module QpX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Definition Ytp:=List.map strlit["beacon_roots_address";"history_storage_address";"withdrawal_request_address";
"consolidation_request_address";"builder_deposit_address";"builder_exit_address"].
Definition Yaub k(p:prog 64):=match p with
|Seq(Call(Some(Some(Global,g),None))f[Const n])_=>bool_decide(k=g)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)
|_=>false end.
Definition YaeH k:=match initializer_target(Yaub k)Yzv with Some(Seq _ tail)=>tail|_=>Skip end.
Lemma Ya5p key:List.In key Ytp ->
initializer_target(Yaub key)Yzv=Some(Seq(Yk2 key 24)(YaeH key)).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Definition Y0v k:bool:=
let tail:=YaeH k in let site:=Seq(Yk2 k 24)tail in
forallb(YaE(Yaub k)Qct.writer_family)(functions guestAst) &&
forallb(YaE(Yaub k)Yjl)(functions guestAst) &&
forallb(entry_ok k YC7)(functions guestAst) &&
keeps_key k YC7 tail && arena_check Ydv5 tail &&
negb(bool_decide(k=strlit "heap_ptr")) && Yaub k site.
Example verify_system_target_allocations:forallb Y0v Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yeam {F}(k:mlstring)(s:state 64 F):=exists ptr,
FLOOKUP(globals s)k=Some(ValWord ptr) /\sourceBase<=w2n ptr /\YaG(w2n ptr+24)(globals s).
Theorem YdSM {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->Yeam key t.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[exact Low|]].
exact(Yp8 _(Ytr _)_(Yeuh _)_ Effects v last _ Mv Floor Tail Logic.I).
Qed.
End QpX.

Module QasI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QT QN QG QJ Qaf Qao Qch QaU Qdb QaZ Qbz QpX Qax QQ Qk0 QpR ProtectedGlobal Qam QbB.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation checked_name:=(strlit "process_checked_system_transaction").
Local Abbreviation unchecked_name:=(strlit "process_unchecked_system_transaction").
Definition Yd00(is_checked:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ tail)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")&&
match tail with Seq _ _=>is_checked|DecCall _ _ _ _ _=>negb is_checked|_=>false end
|_=>false end.
Definition YaLp is_checked f:=bool_decide(f=if is_checked:bool then checked_name else unchecked_name).
Lemma Yhfe b:
forallb(YqF(Yd00 b)(YaLp b))(functions guestAst)=true /\
forallb(YaE(YhI(Yd00 b)(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;split;reflexivity. Qed.
Definition YcWC(p:prog 64):=match p with DecCall _ _ f(Var Local k::_)_|Call _ f(Var Local k::_)=>
bool_decide(f=unchecked_name)&&bool_decide(k=target)|_=>false end.
Definition YXD:=List.hd Skip(YeS YcWC QG.entry_call).
Definition YbeW:=spine_route YcWC checked.
Example system_forward_ancestry:
YeS YcWC QG.entry_call=[YXD] /\
unique_route YbeW YcWC checked YXD /\slot_route target YbeW checked=true /\
forallb(fun k=>keeps_key k YC7 checked)Ytp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdL1 is_checked scope k:bool:=
match scope with Global=>existsb(fun g=>bool_decide(g=k))Ytp
|Local=>negb is_checked&&bool_decide(k=target)end.
Definition YgcM is_checked(p:prog 64):=let classify f args:=
YaLp is_checked f && negb(match args with Var scope k::_=>YdL1 is_checked scope k|_=>false end)in
match p with Call _ f args|DecCall _ _ f args _=>classify f args|_=>false end.
Lemma Yh18 b:forallb(YaE(YgcM b)(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma Ylsm {F} (b:bool)(start s:state 64 F)p args:
code start=Yi ->reached QG.entry_call start p s ->
YJ p(if b then checked_name else unchecked_name)args ->
exists scope k rest,args=Var scope k::rest /\YdL1 b scope k=true.
Proof.
intros C At Here;pose proof(YaT _ _(Yh18 b)QG.entry_call start p s C ltac:(destruct b;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
cbn[YgcM]in Good;
assert(Name:YaLp b(if b then checked_name else unchecked_name)=true)by(destruct b;reflexivity);
rewrite Name in Good;cbn[andb]in Good;apply Bool.negb_false_iff in Good.
all:destruct args as[|arg rest];[discriminate Good|destruct arg;try discriminate Good;do 3 eexists;split;[reflexivity|exact Good]].
Qed.
End QasI.

Module Qpr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QbH QasI QT QN QG QJ Qaf Qao QaU Qch Qdb Qbz QaZ QpX Qax QQ QpR ProtectedGlobal Qam QbB QbD QU Qaa.
Local Opaque evaluate guestAst Yi.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Definition Ydb2(b:bool):=if b then checked else unchecked.
Lemma Yltw {F}(b:bool)(s:state 64 F)scope key rest ls rt ptr:
code s=Yi ->QJ.entry_call s(if b then ch else un)(Var scope key::rest)(Ydb2 b)ls rt ->
Ya(set_locals ls(dec_clock s))target ptr ->eval s(Var scope key)=Some(ValWord ptr).
Proof.
intros C(vs & A & L & _)Ptr;cbn[extra.OPT_MMAP]in A.
destruct(eval s(Var scope key))as[val|]eqn:Read;[|discriminate A].
destruct(extra.OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C in L;destruct b.
- assert(Fn:FLOOKUP Yi ch=Some([(target,One)],(checked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L].
subst ls;change(Some val=Some(ValWord ptr))in Ptr;exact Ptr.
- assert(Fn:FLOOKUP Yi un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L];subst ls.
destruct vals as[|v1[|v2 rem]];change(Some val=Some(ValWord ptr))in Ptr;exact Ptr.
Qed.
Lemma YcTS {F} (b:bool)(start u:state 64 F)ptr:
code start=Yi ->reached QG.entry_call start(Ydb2 b)u ->Ya u target ptr ->
exists site caller scope key rest,reached QG.entry_call start site caller /\
YJ site(if b then ch else un)(Var scope key::rest) /\YdL1 b scope key=true /\
eval caller(Var scope key)=Some(ValWord ptr) /\globals u=globals caller.
Proof.
intros C At Ptr;destruct(Yhfe b)as(D & Parents).
destruct(Ygb(Yd00 b)(fun _=>false)(YaLp b)D Parents QG.entry_call start u(Ydb2 b)
C ltac:(destruct b;reflexivity)ltac:(destruct b;reflexivity)At ltac:(destruct b;reflexivity))
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YaLp in Name;apply bool_decide_spec in Name;subst fn.
destruct(Ylsm b start caller site args C Visit Here)as(scope & key & rest & -> & Good).
exists site,caller,scope,key,rest;split;[exact Visit|split;[exact Here|split;[exact Good|split;[|reflexivity]]]].
exact(Yltw b caller scope key rest ls rt ptr(YN _ _ C _ _ Visit)Enter Ptr).
Qed.
Lemma Yc1I b k:YdL1 b Global k=true ->List.In k Ytp.
Proof. intro H;apply existsb_exists in H as(g & In & Eq);apply bool_decide_spec in Eq;now subst. Qed.
Theorem YaSc {F}(start s:state 64 F)ptr:
code start=Yi ->reached QG.entry_call start unchecked s ->Ya s target ptr ->
exists key,List.In key Ytp /\FLOOKUP(globals s)key=Some(ValWord ptr).
Proof.
intros C At Ptr;destruct(YcTS false start s ptr C At Ptr)as(site & caller & scope & key & rest & Visit & Here & Good & Arg & G).
destruct scope.
- change(bool_decide(key=target)=true)in Good;apply bool_decide_spec in Good;subst key.
assert(Mat:YcWC site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct system_forward_ancestry as(Catalog & Unique & Safe & Stable).
pose proof(Yc9 _ _ _ _ _ C Visit Mat)as Member;rewrite Catalog in Member;destruct Member as[<-|[]].
destruct(Ye9 _ _ _ _ _ _ Unique C Visit)as(entry & Entry & Steps).
pose proof(Yre _ _ _ _ target entry caller Unique Safe(YN _ _ C _ _ Entry)Steps)as Slot.
change(FLOOKUP(locals caller)target=Some(ValWord ptr))in Arg;rewrite Slot in Arg.
destruct(YcTS true start entry ptr C Entry Arg)as(p & u & sc & k & args & V & Call & Allow & A & Gl).
destruct sc;[discriminate Allow|].
pose proof(Yc1I true k Allow)as Key;exists k;split;[exact Key|].
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations k Key)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite G,(proj2(Yam _ _ Closed _ _ _ _(YN _ _ C _ _ Entry)
((proj1(forallb_forall _ _))Stable k Key)(Yd3 _ _ _ _ _ Steps))),Gl;exact A.
- exists key;split;[exact(Yc1I false key Good)|rewrite G;exact Arg].
Qed.
End Qpr.

Module Qfa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YaEp {F} n p(s t:state 64 F):
evaluate(fst(split_sequence n p),s)=(None,t) ->reached p s(snd(split_sequence n p))t.
Proof.
revert p s t;induction n as[|n IH];intros p s t Run.
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root.
- destruct p;try solve[change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root].
cbn[split_sequence]in *;destruct(split_sequence n p2)as[a b]eqn:Parts;cbn[fst snd]in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[res|]mid]eqn:E;[discriminate Run|].
specialize(IH p2 mid t);rewrite Parts in IH;refine(Yn _ _ _ _ _ _ _(IH Run)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact E].
Qed.
Definition YHq(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")
|_=>false end.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Example before_system_fork:forallb(YaE YHq YN5)(functions guestAst)=true /\
init_spine YHq YN5 13 YoD=true /\
snd(split_sequence 13 YoD)=Seq Y3m YBU /\YHq sys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylss {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start Yzv u /\evaluate(Yzv,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached YBU last sys s /\code last=Yi.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(YahO _ _ 13 YoD main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(YaEp 13 YoD main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y3m YBU)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y3m _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y3m,x)=(None,_) |- _=>destruct(YcW x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(Yzv,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
End Qfa.

Module Qpo.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import Qah Qcu Qfa QpX QpR QT QN QG QQ QJ Qax QfC Qlb QkR QcI Qct Qdg QbO Qao QaN Qk0 ProtectedGlobal Qae QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_heap_checks:
forallb(YaE YHq Qct.writer_family)(functions guestAst)=true /\
excludes_site YlV YC7 YBU=true /\YjK[]YBU=true /\YhO YBU=true /\
forallb(fun k=>keeps_key k YC7 YBU)Ytp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yd1c {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->
List.In key Ytp ->Yeam key s.
Proof.
intros M B At Member;destruct(Ylss start s(proj1 M)At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(YdSM start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct sys_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(Yam _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(Ym0 YBU last(w2n ptr+24)C _ YHq Table Marks Pure _ _ _ Post(proj2(proj2(proj2 before_system_fork)))).
+ intros p u args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(YaG(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qpo.

Module Qvm.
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
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QmU QboG QfD QvR Qdb QdC QcB.
Definition YdIj p:=YkT2 p || Ye2V p.
Example message_alloc_excludes_writers:forallb(YaE YdIj YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_alloc_excludes_initializers:forallb(YaE YdIj Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycve {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YC QG.entry_call s lower ->YB QG.entry_call s lower ->
YdIj p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y7 u.
Proof.
apply(YkX YdIj s u p lower message_alloc_excludes_writers message_alloc_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma YQQ {F}(start:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ybec start lower.
Proof. intros M B U P p s H At Low;destruct H as[H|H];subst p;lazymatch type of At with reached _ _ ?q _=>exact(Ycve start s q lower M B U P eq_refl At Low)end. Qed.
End Qvm.

Module Qapm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Definition system_fields:=match Yah6 with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YKZ system_fields.
Import QaN Qq2 QzS Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Import Qbjr.
Local Lemma Yjhn {F} ptr : @Qbjr.target_phase ptr 32 F false Qq2.system_field_steps Qq2.system_fields.
Proof. Qbjr.install_target_field. Qed.
Theorem YhfJ {F}(start last:state 64 F)msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->
exists ptr,Ya last(strlit "target")ptr /\sourceBase<=w2n ptr /\Yra last msg /\Yj last msg 24=panSem.Word ptr /\Yj last msg 32=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(Yc3T start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(YaSc start sys ptr C Root Target)as(key & Member & Actual).
destruct(Yd1c start sys key Map0 B Root Member)as(other & G & Low & Floor);rewrite Actual in G;injection G as <-.
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YN _ _ C _ _ Root)Route);exact Target. }
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(Yd3 _ _ _ _ _ Steps)as Reach.
pose proof(YaH _ _ _ _ Reach)as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yre _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;
destruct(YbcR st _ _(proj1 Map)Arena B)as(m & -> & Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:Qbjr.target_fact ptr 24 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
assert(Fact32:Qbjr.target_fact ptr 32 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(Yjhn ptr entry last m Fact32 Rest)as(_ & _ & _ & _ & Rec).
destruct(Qbjr.Ygcl ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;exact(conj Last(conj Low(conj R(conj(Cell eq_refl)(Rec eq_refl))))).
Qed.
End Qapm.

Module Qev.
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
Definition YrV {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\YzJ s owner tab stop code_row.




Definition Ygtx {F}(s:state 64 F)(owner tab:word 64):=exists bs block frontier,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yaj s bs 72 block /\YyJ s frontier block 20 24 YzC /\
w2n frontier<=w2n(owner+n2w 40)%w /\w2n frontier<=w2n tab.
Lemma YfE9 {F}(s t:state 64 F)owner tab stop ret:
mapped s ->YrV s owner tab stop ->Ygtx s owner tab ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YrV t owner tab stop.
Proof.
intros M(Ts & (Dom & Handle) & Fit & Table) (bs & block & frontier & Bs & Slot & Empty & Lower & Before)Run.
destruct(YcPc s t bs block frontier 20 24 ret M Bs Slot Empty Run)as(Gl & Live & Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Same.
split;[rewrite Gl;exact Ts|split;[split;[rewrite Same;exact Dom|unfold Yj;rewrite Keep by exact Lower;exact Handle]|split;[exact Fit|]]].
apply(YMd s t stop stop tab _ _ _ Table(N.le_refl _)Same);intros off Sm;unfold Yj;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt stop);lia);lia].
Qed.
Import Qapm Qaf Qbz QaN QbG Qai Qcl.
End Qev.

Module Qd4.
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


Definition older_words {F}(s t:state 64 F)(base:word 64):=forall a,88<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a.
End Qd4.

Module QcCp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Import alignment.
Import QaDg QaES QOb.
Theorem YiR6 {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\YalQ t te 25.
Proof.
intros C H Align Fit E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 200)val C eq_refl B)as(m & Hp & Space & Lim & -> & Mem & G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as <-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last;unfold Yo in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hp;rewrite H in Hp;injection Hp as <-.
split;[reflexivity|].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YX1 in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
change(YalQ z te 25).
refine(YbBu 200 _ z te _ ltac:(vm_compute;reflexivity)eq_refl _ _ Align Fit Clear).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord te) |+ (strlit "n",ValWord(n2w 200)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary Yf1s {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\Yj t te 152=panSem.Word(n2w 0).
Proof.
intros C H A Room Run;destruct(YiR6 s t te ret C H A Room Run)as[Result Words].
split;[exact Result|exact(Words 19 eq_refl)].
Qed.
End QcCp.

Module Qaa1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Import QdS Qdb QeA QcCp.
Definition Ydb5:=match find_binding(strlit "te")(Yh guestFn_process_unchecked_system_transaction)
with Some(DecCall _ _ _ _ b)=>b|_=>Skip end.
Definition Yera:=List.repeat seq_second 5.
Section Setup.
Context {F:Type}(te sender target:word 64).
Definition Yc9m(s:state 64 F):=Ya s(strlit "te")te /\ Ya s(strlit "target")target /\
FLOOKUP(globals s)(strlit "vm_system_address")=Some(ValWord sender) /\Yo s(Yaa te(n2w 200)) /\Yj s te 152=panSem.Word(n2w 0).
Definition Ye7a ds p:=forall s t,Yc9m s ->follows_route ds p s Yah6 t ->Yc9m t.
Lemma setup_store_step ds p off rhs:off<=88 ->p<>Store(increment(strlit "te")(n2w off))rhs ->
w2n te+200<=dimword 64 ->
(forall s v,Yc9m s ->eval s rhs=Some v ->N.of_nat(List.length(flatten v))<=4) ->
Ye7a ds p ->Ye7a(seq_second::ds)(Seq(Store(increment(strlit "te")(n2w off))rhs)p).
Proof.
intros Small Diff Room Width More s last H(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
destruct H as(T & K & G & Heap & Z);apply(More u last);[|exact Tail].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybi _ _ _ _ W)as[L Gl];
destruct(YKr _ _ s u None _ 32(Ybc s _ te(n2w off)T)
ltac:(rewrite Yq by lia;lia)ltac:(intros v V;pose proof(Width s v(conj T(conj K(conj G(conj Heap Z))))V);lia)W)as(_ & Keep)end.
unfold Yc9m,Ya,Yj,Yo in *;rewrite L,Gl,Keep;[auto|right;rewrite !Yq by lia;lia].
Qed.
Lemma YaYu(s:state 64 F)a v:eval s(panLang.Load(Comb[One;One;One;One])a)=Some v ->
N.of_nat(List.length(flatten v))<=4.
Proof.
cbn[eval];destruct(eval s a)as[[[w]| |]|];intro E;try discriminate E.
destruct(is_wf_shape _ _)eqn:Q in E;try discriminate E.
pose proof((proj1 mem_loads_some_shape_eq)_ _ _ _ _ _ E)as Sh.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)
by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,length_flatten_eq_size_of_shape;rewrite Sh;reflexivity.
Qed.
Lemma YjdY:w2n te+200<=dimword 64 ->Ye7a Yera Ydb5.
Proof.
intro Room;unfold Ydb5,Yera;cbn[List.repeat].
repeat first[apply setup_store_step;[lia|discriminate|exact Room| |]|
solve[intros s v(T & K & G & Z)E;first[change(FLOOKUP(globals s)(strlit "vm_system_address")=Some v)in E;rewrite G in E;injection E as <-;change(1<=4);lia
|change(FLOOKUP(locals s)(strlit "target")=Some v)in E;unfold Ya in K;rewrite K in E;injection E as <-;change(1<=4);lia
|eapply YaYu;exact E|injection E as <-;change(1<=4);lia]]].
intros s t H(_ & <-);exact H.
Qed.
End Setup.
End Qaa1.

Module Qanv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Import QdS Qdb QeA QcCp.
Import alignment.
Import SourceSemantics.
Import Qaa1 QOb QEz QcA Qdw QbK Qau Qaj Qab Qbz Qir.
Definition Yd0X:=DecCall(strlit "te")One(strlit "te_new")[]Ydb5.
Definition YfUo:=binding_tail::Yera.
Definition YhfI:=path_mark Ydcc YKZ.
Example environment_message_route:unique_route YfUo YhfI Yd0X Yah6.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfUl {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->w2n te<=scratchStart ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
w2n te+200<=w2n(Yaa te(n2w 200))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 200)val C eq_refl B)as(p & Old & Space & Lim & _)end.
change(Yo s p)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as <-.
exact(conj(Space Hi)Lim).
Qed.
Local Opaque guestAst.
Theorem Yejg input ctxt s0 k last target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yah6 last ->
Ya last(strlit "target")target ->
exists te,Ya last(strlit "te")te /\sourceBase<=w2n te /\w2n te+200<=scratchStart /\aligned 3 te /\
Yj last te 152=panSem.Word(n2w 0) /\Yo last(Yaa te(n2w 200)) /\w2n te+200<=w2n(Yaa te(n2w 200)).
Proof.
intros D start At Last.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct(Ye9 _ _ _ _ _ _ environment_message_route(proj1 M)At)as(s & Site & Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Target:Ya s(strlit "target")target).
{ unfold Ya in Last|-*;rewrite(Yre _ _ _ _(strlit "target")_ _ environment_message_route ltac:(vm_compute;reflexivity) (proj1 Me)Path)in Last;exact Last. }
destruct(YcDY start s Yd0X M Base eq_refl Site)as(te & Hp & Lo & Hi & Al).
destruct Path as(q & b & [= <-] & Edge & Tail).
destruct(YoS _ _ _ _ _ _ _ _ s b environment_message_route(proj1 Me)Edge)as(pc & ls & rt & ret & z & (vs & Args & Lookup & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn Lookup)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdHp st z ret(proj1 Me)Run)as(p & Old & Eq & Next & Space);
change(Yo s p)in Old;unfold Yo in Old;rewrite Hp in Old;injection Old as <-;
pose proof(YfUl st z te ret(proj1 Me)Hp Hi Run)as Bounds;
destruct(Yf1s st z te ret(proj1 Me)Hp Al ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia)Run)as[-> Zero]end.
lazymatch type of Tail with follows_route _ _ ?entry _ _=>set(b:=entry)in * end.
assert(Rb:reached QG.entry_call start Ydb5 b)by(eapply reached_child;[exact Site|exact Edge]).
assert(Sender:Yhq b(strlit "vm_system_address")).
{ apply(Yqg _ _ _ _ _ Rb);change(Yhq s0(strlit "vm_system_address")).
eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
destruct Sender as(sender & Sender).
assert(Fields:Yc9m te sender target b).
{ split;[unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Target.
- exact(conj Sender(conj Next Zero)). }
destruct(YjdY te sender target ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia)b last Fields Tail)as(AtTe & _ & _ & HpLast & Value).
exists te;split;[exact AtTe|split;[exact Lo|split;[lia|auto 6]]].
Qed.
End Qanv.

Module QfA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QbH QasI QT QN QG QJ Qaf Qao QaU Qch Qdb Qbz QaZ QpX Qax QQ QpR ProtectedGlobal Qam QbB QbD QU Qaa.
Local Opaque evaluate guestAst Yi.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Import Qpr.
Theorem YktL {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start unchecked s ->
exists t d n,Ya s target t /\Ya s(strlit "data")d /\Ya s(strlit "data_n")n.
Proof.
intros C At;destruct(Yhfe false)as(D & Parents).
destruct(Ygb(Yd00 false)(fun _=>false)(YaLp false)D Parents QG.entry_call start s(Ydb2 false)
C eq_refl eq_refl At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YaLp in Name;apply bool_decide_spec in Name;subst fn.
destruct Enter as(vs & _ & Lookup & _);unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Visit)in Lookup.
assert(Fn:FLOOKUP Yi un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in Lookup;change(Ydb2 false)with unchecked in Lookup.
destruct(_ && _)%bool eqn:Shapes in Lookup;[|discriminate Lookup].
pose proof(f_equal(fun x=>match x with Some(_, (l,_))=>l|None=>ls end)Lookup)as Loc;cbn iota beta in Loc;subst ls.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x b xs X Rest];subst;inversion Rest as[|a y b ys Y Tail];subst;inversion Tail as[|a z b zs Z Nil];subst;inversion Nil;subst.
destruct(Ye4 _(eq_sym X))as[t ->];destruct(Ye4 _(eq_sym Y))as[d ->];destruct(Ye4 _(eq_sym Z))as[n ->].
exists t,d,n;repeat split;reflexivity.
Qed.

Import Qir Qanv Qaa1 QeA.
Definition before_message:=seq_second::binding_tail::YfUo.
Example argument_path:unique_route before_message YhfI unchecked Yah6.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgLr {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start Yah6 s ->
exists t d n c len,Ya s target t /\Ya s(strlit "data")d /\Ya s(strlit "data_n")n /\
FLOOKUP(locals s)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord len]).
Proof.
intros C At;destruct(Ye9 _ _ _ _ _ _ argument_path C At)as(sys & Site & Route).
destruct(YktL _ _ C Site)as(t & d & n & T & D & N).
pose proof(YN _ _ C _ _ Site)as Cs.
assert(Keep:forall key,List.In key[target;strlit "data";strlit "data_n"] ->
FLOOKUP(locals s)key=FLOOKUP(locals sys)key).
{ intros key[<-|[<-|[<-|[]]]];eapply(Yre _ _ _ _ _ _ _ argument_path);first[exact Cs|exact Route|vm_compute;reflexivity]. }
destruct Route as(q & mid & [= <-] & First & q2 & after & [= <-] & Binding & Rest).
assert(Cm:code mid=Yi)by(eapply Ye5;[exact Cs|exact First]).
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local target]YkT)
mid YkT after)in Binding.
assert(Ca:code after=Yi)by(eapply Ye5;[exact Cm|exact Binding]).
pose proof(Yre _ _ _ _(strlit "code")_ _ environment_message_route ltac:(vm_compute;reflexivity)Ca Rest)as KeptCode.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cm Fn L)as Bad;discriminate Bad end.
- match goal with H:shape_of ?v=Comb[One;One] |- _=>destruct(YKh v H)as(c & len & ->)end.
exists t,d,n,c,len;unfold Ya;rewrite(Keep target),(Keep(strlit "data")),(Keep(strlit "data_n")),KeptCode;
try solve[cbn[List.In];tauto];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QfA.

Module QBV.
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
Definition Ydj1(base a:word 64):=a<>(base+n2w 56)%w /\a<>(base+n2w 64)%w /\a<>(base+n2w 72)%w.
Lemma YdjM {F}(s t:state 64 F)base off:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->evaluate(Ye6F off,s)=(None,t) ->
globals t=globals s /\forall a,a<>(base+n2w off)%w ->memory t a=memory s a.
Proof.
intros G Run;destruct(Ybi _ _ _ _ Run)as(_ & Gl);split;[exact Gl|].
assert(Addr:eval s(YUA(strlit "bs")(n2w off))=Some(ValWord(base+n2w off)%w)).
{ unfold YUA;cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(YaR4 s t _(panLang.Const(n2w 0))_(Word(n2w 0))Addr eq_refl Run))).
Qed.
Theorem YhLp {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yo s hp ->
aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(Ycgz,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
records_in_order t base hp stop[YaC] /\
forall a,w2n a+8<=w2n hp ->Ydj1 base a ->memory t a=memory s a.
Proof.
intros M G Hp Al Low Room Limit Run;destruct(YcM _ _ _ _ _ _ Run)as(u & W1 & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(v & W2 & Last).
destruct(YdjM s u base 56 G W1)as(G1 & F1).
destruct(YdjM u v base 64 ltac:(rewrite G1;exact G)W2)as(G2 & F2).
assert(C:@YaQU F(strlit "bs")80[YaC](YasW(strlit "bs")YaC journal_tail)).
{ apply YgO2;[now right|vm_compute;reflexivity|intros r[<-|[]];vm_compute;discriminate|intros r[]|apply Ygep]. }
destruct(C v t base hp ret(YP _ _ _ _ W2(YP _ _ _ _ W1 M))ltac:(rewrite G2,G1;exact G)
ltac:(unfold Yo;rewrite G2,G1;exact Hp)Al Low Room Limit Last)as(stop & H & A & End & Result & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact End|split;[exact Result|]]]].
intros a Bound(D1 & D2 & D3);rewrite(Frame a Bound),F2,F1;try assumption;[reflexivity|].
intros r[<-|[]];exact D3.
Qed.
End QBV.

Module QBW.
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
Import Qud Qbs Qlm QtH QkA Qq8.
Import QbI QY QaI.

Import QaB Qak Qah QyO Qgt.
Import Qsj.
Import Qcq.
Import QaO QdR.
Lemma YdQu {F}(s t:state 64 F)base lo hi rows width(untouched:word 64->Prop):
records_in_order s base lo hi rows ->w2n base+width<=w2n lo ->
memaddrs t=memaddrs s ->
(forall r,List.In r rows ->record_offset r+8<=width /\untouched(base+n2w(record_offset r))%w) ->
(forall a,w2n base+width<=w2n a ->untouched a) ->
(forall a,w2n a+8<=w2n hi ->untouched a ->memory t a=memory s a) ->
records_in_order t base lo hi rows.
Proof.
intros Table;revert lo Table;induction rows as[|r rs IH];intros lo Table Begin Dom Fields High Frame;[exact Table|].
destruct Table as(tab & stop & L & (Slot & Bound & Empty) & R & Tail).
destruct(Fields r(or_introl eq_refl))as(Offset & Safe).
pose proof(w2n_lt hi)as Lim.
exists tab,stop;split;[exact L|split;[|split;[exact R|apply(IH stop Tail ltac:(lia)Dom);[intros r' I;apply Fields;now right|exact High|exact Frame]]]].
split;[destruct Slot as(D & Read);split;[rewrite Dom;exact D|unfold Yj;rewrite Frame;[exact Read|rewrite Yq by lia;lia|exact Safe]]|split;[exact Bound|]].
apply(YMd s t stop stop tab _ _ _ Empty ltac:(lia)Dom).
intros k K;unfold Yj;apply Frame;[rewrite Yq by lia;lia|apply High;rewrite Yq by lia;lia].
Qed.


Lemma Ykz2 {F}(s:state 64 F)base lo mid hi rows more:
w2n mid<=w2n hi ->records_in_order s base lo mid rows ->records_in_order s base mid hi more ->
records_in_order s base lo hi(rows++more).
Proof.
intros Grow;revert lo;induction rows as[|r rs IH];intros lo H T.
- change(w2n lo<=w2n mid)in H;cbn[app];destruct more as[|x xs];[cbn[records_in_order]in *;lia|].
destruct T as(tab & stop & A & Table & B & Tail);exists tab,stop;split;[lia|auto].
- destruct H as(tab & stop & L & Table & E & Tail);exists tab,stop;split;[exact L|split;[exact Table|split;[lia|exact(IH stop Tail T)]]].
Qed.
End QBW.

Module QB4.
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
Theorem YhLQ {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(YAa,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\exists stop,Yo t stop /\aligned 3 stop /\
w2n hp<=w2n stop<=w2n Yy /\records_in_order t base hp stop(block_rows++[YaC]).
Proof.
intros M G P Al Low B Limit Run.
split;[rewrite(Yao _ _ block_state_unchanged_by_tables(YAa,s) (proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact G|].
rewrite block_initializer_shape in Run;destruct(YcM _ _ _ _ _ _ Run)as(u & Store & Tail).
destruct(Ybi _ _ _ _ Store)as(_ & Gu).
destruct(YeXZ(strlit "bs")80 block_rows Ycgz u t base hp ret(or_intror eq_refl)block_rows_checked
(YP _ _ _ _ Store M)ltac:(rewrite Gu;exact G)ltac:(unfold Yo;rewrite Gu;exact P)Al Low B Limit Tail)
as(mid & after & (Ptr & A & Grow & Prefix & _) & Map & _ & Bind & Extra).
destruct(YhLp mid t base after ret Map Bind Ptr A ltac:(lia)ltac:(lia)ltac:(lia)Extra)
as(stop & Final & Aligned & End & Last & Same).
exists stop;split;[exact Final|split;[exact Aligned|split;[lia|]]].
apply(Ykz2 t base hp after stop block_rows[YaC]ltac:(lia));[|exact Last].
apply(YdQu mid t base hp after block_rows 80(Ydj1 base)Prefix B(proj1(evaluate_invariants _ _ _ _ Extra))).
- intros r In;pose proof(Yif 80 block_rows block_rows_checked r In)as Width;split;[exact Width|].
assert(L:w2n base+80<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Small:record_offset r<=48)by(cbv[block_rows List.In]in In;repeat destruct In as[<-|In];try contradiction;vm_compute;discriminate).
unfold Ydj1;repeat split;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
- intros a H;unfold Ydj1;repeat split;intro E;subst a;rewrite Yq in H by(pose proof(w2n_lt hp);lia);lia.
- exact Same.
Qed.
End QB4.

Module Qef.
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
Definition YGY(p:prog 64):=match p with
|Seq(panLang.Call(Some(Some(Global,k),None))f _)_=>bool_decide(k=strlit "bs" /\ f=strlit "alloc")
|_=>false end.
Definition YMT:=Seq(Yk2(strlit "bs")80)YAa.
Example block_factory_position:prefix_target YGY[] (Yh guestFn_state_init)=Some YMT.
Proof. reflexivity. Qed.
Theorem Yfan {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base stop,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\sourceBase<=w2n base /\
Yo t stop /\aligned 3 stop /\w2n base+80<=w2n stop<=w2n Yy /\
records_in_order t base(Yaa base(n2w 80))stop(block_rows++[YaC]).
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
destruct(YhLQ mid last base h ret(YP _ _ _ _ Alloc Mu)B H Al ltac:(lia)Room High Init)
as(Binding & stop & Post & A & End & Tables).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd Keep)as G2;change(globals t=globals last)in G2.
pose proof(YP _ _ _ _ Run M)as Mt;pose proof(YP _ _ _ _ Whole Mu)as Ml.
assert(Dom:memaddrs t=memaddrs last)by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,stop;split;[rewrite G2;exact Binding|split;[exact Low|split;[unfold Yo;rewrite G2;exact Post|split;[exact A|split;[lia|]]]]].
apply(YdQu last t base h stop _ 80(fun _=>True)Tables Room Dom).
- intros r Inside;split;[|exact Logic.I];apply in_app_or in Inside as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End Qef.

Module QBu.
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
Example block_record_floor_checks:
forallb(YaE YGY YIr)(functions guestAst)=true /\
forallb(YaE YGY writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbnV {F} a b(s dest:state 64 F)p:
code s=Yi ->YGY(Seq a b)=false ->excludes_site YGY YIr a=true ->YGY p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 block_record_floor_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YfvM {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YGY p=true ->reached QG.entry_call s p u ->YaG(w2n YF)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YbnV Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YbnV Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YbnV YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(Ym0 YC9 c(w2n YF)Cc _ YGY(proj2 block_record_floor_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QBu.

Module Qapz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import Qq2.
Section Environment.
Variable ptr slot:word 64.
Variable contents:panSem.word_lab 64.
Definition YbYx {F}(paid:bool)(s:state 64 F)msg:=mapped s /\Ya s(strlit "m")msg /\Yra s msg /\ Ya s(strlit "te")ptr /\
(paid=true ->Yj s msg 8=panSem.Word ptr) /\w2n slot<w2n msg /\memory s slot=contents.
Definition Ycma {F} paid ds p:=forall(s last:state 64 F)msg,YbYx paid s msg ->
follows_route ds p s Yg0 last ->YbYx true last msg.
Definition YcPt {F} paid next p:=forall(s t:state 64 F)msg,YbYx paid s msg ->evaluate(p,s)=(None,t) ->YbYx next t msg.
Lemma YiCL {F} paid next a b ds:a<>b ->@YcPt F paid next a ->
@Ycma F next ds b ->@Ycma F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma Yerc {F} paid next s t msg off rhs:
off<176 ->YbYx paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg 8=panSem.Word ptr) ->YbYx next t msg.
Proof.
intros Off(Map & M & Region & Environment & _ & Small & Old)W Keep;destruct(Ybi _ _ _ _ W)as(L & G).
split;[eapply YP;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(Yad4 s t msg G Region)|split;[unfold Ya;rewrite L;exact Environment|split;[exact Keep|split;[exact Small|]]]]]].
destruct Region as(hp & fp & sp & P & Ord & Top);rewrite <-Old;apply(Ysh s t _ _(msg+n2w off)%w(w2n msg)Map(Ybc s _ msg(n2w off)M)ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)W slot Small).
Qed.
Lemma YhIT {F} off rhs:off<176 ->@YcPt F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros Off s t msg H W;eapply Yerc;[exact Off|exact H|exact W|discriminate]. Qed.
Lemma YiCO {F}:@YcPt F false true(Store(increment(strlit "m")(n2w 8))(Var Local(strlit "te"))).
Proof.
intros s t msg H W;eapply Yerc with(off:=8);[lia|exact H|exact W|intro _H].
exact(proj1(proj2(YbE _ _ _ _ _ _(Ybc _ _ _ _(proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "te"))=Some(ValWord ptr))W))).
Qed.
Lemma YjoK {F} off e:8<off<176 ->@YcPt F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply Yerc with(off:=off);[lia|exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas & _).
specialize(Gas eq_refl);unfold Yj in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(Ysh s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybc _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma YiCM {F}:@YcPt F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma YiCA {F}:@Ycma F true[]Yg0.
Proof. intros s last msg H(_ & <-);exact H. Qed.
Lemma YiCN {F} key args b ds:key<>strlit "m" ->key<>strlit "te" ->b<>Yh guestFn_htab_new ->
@Ycma F true ds b ->@Ycma F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg(Map & M & (hp & fp & sp & Ptr & Ord & End) & Environment & Paid & Small & Old) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(YbKx _ _ _ _ _ _ _(msg+n2w 8)%w L Map B))as Frame;
pose proof(proj1(YbKx _ _ _ _ _ _ _ slot L Map B))as SlotFrame;
pose proof(YP _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Clean).
destruct(SlotFrame _ _ _ Ptr Ord ltac:(lia))as(_ & _ & _ & _ & Kept).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Environment]|].
split;[|split;[exact Small|cbn[set_var set_locals memory];rewrite Kept;exact Old]].
intro _H;unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

Lemma Yjg3 {F}:@Ycma F false system_field_steps system_fields.
Proof.
repeat first[exact YiCA|
eapply YiCL;[discriminate|first[apply YiCO|apply YhIT;reflexivity|apply YjoK;split;reflexivity|apply YiCM]|]|
apply YiCN;[discriminate|discriminate|discriminate|]].
Qed.
End Environment.
End Qapz.

Module QcCq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Import alignment.
Import QbmO QaDg QaES.
Theorem Yf1F {F}(s t:state 64 F)m ret:
code s=Yi ->Yo s m ->aligned 3 m ->w2n m+176<=dimword 64 ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\YalQ t m 22.
Proof.
intros C Hp Al Room E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 176)val C eq_refl B)as(base & At & Space & Lim & -> & Mem & G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as <-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
split;[reflexivity|].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
exact(Yfw3 entry z m p ls2 rt2 val Ce L2 Al Room Clear).
Qed.
End QcCq.

Module QcTP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Definition Yccq:list(exp 64):=[
Var Global(strlit "be");Var Local(strlit "te");Var Global(strlit "vm_system_address");
Var Local(strlit "target");Var Local(strlit "data");Var Local(strlit "data_n");
RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"));
Const(n2w 30000000);Panop Mul[Const(n2w 97920);Const(n2w 16)]].
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Definition scalar_inputs:=forall(s:state 64 F),locals s=locals entry ->globals s=globals entry ->
forall e,List.In e Yccq ->forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=1.
Definition YiNW(early:bool)(s:state 64 F):=mapped s /\Ya s(strlit "m")msg /\Yra s msg /\
Yj s msg 136=Yj entry msg 136 /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition YbZi early ds p:=forall s last,YiNW early s ->follows_route ds p s Yg0 last ->Yj last msg 136=Yj entry msg 136.
Lemma YiNZ early off e ds b:
(early=true /\ off+8<=136 /\List.In e Yccq \/136<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs ->
YbZi early ds b ->YbZi early(seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last(Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybi _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply YP;eassumption|split;[unfold Ya;now rewrite L|split;[eapply Yad4;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold Yj.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(YKr _ _ s u None _ 8(Ybc s _ msg(n2w off)M)
ltac:(rewrite Yq by lia;lia)ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia)Run)as(_ & Keep).
apply Keep;right;rewrite !Yq by lia;lia.
+ apply(Ysh s u _ _(msg+n2w off)%w(w2n msg+off)Map(Ybc _ _ _ _ M)ltac:(rewrite Yq by lia;lia)Run);rewrite Yq by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma YiN0 early key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->
YbZi false ds b ->YbZi early(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last(Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(YbKx _ _ _ _ _ _ _(msg+n2w 136)%w L Map B))as Frame;
pose proof(YP _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma YiNY early ds b:Skip<>b ->YbZi early ds b ->YbZi early(seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem Yh8a:scalar_inputs ->YbZi true system_field_steps system_fields.
Proof.
intro Width;repeat first[apply YiNZ;[first[right;split;reflexivity|left;split;[reflexivity|split;[apply N.leb_le;reflexivity|cbn[Yccq List.In];tauto]]]|discriminate|exact Width|]|
apply YiN0;[discriminate|discriminate|]|apply YiNY;[discriminate|]].
intros s last(_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem Yltx {F}(entry last:state 64 F)msg te target data len be sender c n:
mapped entry ->Ya entry(strlit "m")msg ->Yra entry msg ->
Ya entry(strlit "te")te ->Ya entry(strlit "target")target ->
Ya entry(strlit "data")data ->Ya entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry Yg0 last ->
Yj last msg 136=Yj entry msg 136.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(Yh8a entry msg _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold Ya in *;cbn[Yccq List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
End QcTP.

Module QcCr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import QaN Qq2 QzS Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Import Qad Qanv Qapz Qwl QbK Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QcCq.
Lemma Yf1t {F}(s t:state 64 F)ret:code s=Yi ->Y7 s ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\Yra t m /\Yj t m 136=panSem.Word(n2w 0).
Proof.
intros C Arena Run;destruct(YbcR s t ret C Arena Run)as(m & -> & R).
destruct(Ya6y s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(Yf1F s t hp _ C H ltac:(unfold YbK in Ord;tauto)Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero 17 eq_refl)]].
Qed.
End QcCr.

Module Q4U.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import QaN Qq2 QzS Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Import Qad Qanv Qapz Qwl QbK Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QcCq QcTP QfA QcCr.
Local Abbreviation fields:=Qq2.system_fields.
Local Abbreviation steps:=Qq2.system_field_steps.
Example message_flag_route:unique_route steps YKZ fields Yg0.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YktO input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Yj last msg 136=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Steps))as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(YgLr _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(Yejg input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,Yhq s0 key ->Yhq u key).
{ intros key H;apply(Yqg _ _ _ _ _ Ru);exact H. }
assert(Be:Yhq u(strlit "be"))by(apply Glob;eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:Yhq u(strlit "vm_system_address"))by(apply Glob;eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;destruct(Yf1t st _ _(proj1 Map)Arena B)as(m & -> & Region & Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Yre _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as <-.
rewrite(Yltx entry last m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Q4U.

Module QiH.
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
Import QJX QaY QpH.
Local Opaque create_branch YFH Yua evaluate Yi.
Import QOW QanP Qanu Qae.
Import QajC QaL Qg0 QG QMi QbK Qaj Qg7 QfO.
Import SourceSemantics Parameters.
Import alignment.
Import QcQ Qac Qaf Qad Qrv Qau QaL.
Import ffi.





Definition Yatl {F}(t:state 64 F)out :=
exists sp fp,holds(YWM out sp fp)(memory t) /\
(sp=n2w 0 \/ (w2n sp<=scratchEnd /\ aligned 3 sp /\YU8 sp fp)).
Definition returned_frame_marks {F}(mid:state 64 F)frame :=
w2n Yy<=w2n frame /\w2n frame+280<=dimword 64 /\
exists sp fp,Yj mid frame 208=panSem.Word sp /\Yj mid frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\YU8 sp fp.
Lemma YBe {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro R;induction R;[reflexivity|eapply N.le_trans;[exact IHR|eapply YDd;eassumption]]. Qed.
End QiH.

Module QaeH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Import QaZ QaP.
Import Qbz QcQ Qf0.
Fixpoint route_keeps_local key ds(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::rest,Seq a _=>framed key a &&route_keeps_local key rest a
|seq_second::rest,Seq a b=>framed key a &&route_keeps_local key rest b
|conditional_yes::rest,If _ a _=>route_keeps_local key rest a
|conditional_no::rest,If _ _ b=>route_keeps_local key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&route_keeps_local key rest b
|_,_=>false end.
Theorem YaKw {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
route_keeps_local key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Ye5 _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;try apply andb_true_iff in Frame as(Safe & Next).
all:rewrite(IH _ _ Tail ltac:(eassumption)Cu Steps).
1,2:inversion Edge;subst;[reflexivity|];eapply(Ybl _ _ Safe);[eassumption|exact Logic.I].
1,2:inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn[set_var set_locals locals];apply Y0p;exact Safe.
+ destruct(YoS _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc & ls & rt & val & z & _ & _ & ->).
cbn[set_var set_locals locals];apply Y0p;exact Safe.
Qed.
Example msg_routes_keep_pointer:route_keeps_local(strlit "msg")Y0u Yjo=true /\
route_keeps_local(strlit "msg")Yfes Yjo=true /\route_keeps_local(strlit "msg")YdcK creation_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaeH.

Module Q2J.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.

Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import QaN QAf Q6M QAz QbFt QbvM Qq2.
Local Opaque Yi guestAst evaluate Yjo creation_body YeY.
Import QaeH QvR Qi9.
Lemma Yfel {F} ds mark body goal(start last:state 64 F)msg:
unique_route ds mark body goal ->route_keeps_local(strlit "msg")ds body=true ->code start=Yi ->
reached QG.entry_call start goal last ->Ya last(strlit "msg")msg ->
exists en,clock last<=clock en /\ reached QG.entry_call start body en /\Ya en(strlit "msg")msg.
Proof.
intros U K C At Msg;destruct(Ye9 _ _ _ _ _ _ U C At)as(en & R & Steps).
exists en;split;[exact(YaaC _ _ _ _ _ Steps)|split;[exact R|]].
unfold Ya in *;rewrite <-(YaKw _ _ _ _ _ en last U K(YN _ _ C _ _ R)Steps);exact Msg.
Qed.
Theorem YgZc {F}(start s:state 64 F)ptr lower:mapped start ->Ybec start lower ->
lower<=clock s ->reached QG.entry_call start Yjo s ->Ya s(strlit "msg")ptr ->w2n ptr+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(YblY _ _ _ _ _ _ _ _ route_callers(proj1 Map)Site Msg)as(p & u & Time & Calls & At & Arg & Same).
destruct Calls as[<-|[<-|[]]].
- assert(Env:forall x,reached QG.entry_call start Yah6 x ->clock u<=clock x ->mapped x /\Y7 x).
{ intros x Rx Earlier;split;[split;[exact(YN _ _(proj1 Map)_ _ Rx)|rewrite(YbN _ _ _ _ Rx);exact(proj2 Map)]|exact(Constructors _ x(or_introl eq_refl)Rx ltac:(lia))]. }
destruct(proj1(YcWH start u ptr(proj1 Map)At Arg Env))as(hp & fp & sp & _ & Ord & End & _);unfold YbK in Ord;lia.
- destruct(YbgT start u ptr Map ltac:(intros x Rx Earlier;exact(Constructors _ x(or_intror eq_refl)Rx ltac:(lia)))At Arg)
as(hp & fp & sp & _ & Ord & End);unfold YbK in Ord;lia.
Qed.
Theorem YbMu {F}(start s:state 64 F)msg lower:mapped start ->Ybec start lower ->
lower<=clock s ->reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(YblY _ _ _ _ _ _ _ _ process_callers(proj1 Map)Site Msg)as(p & u & Time & Calls & At & Arg & Same).
destruct msg_routes_keep_pointer as(Ord & Cre & Child);destruct Calls as[<-|[<-|[]]].
- destruct(Yfel _ _ _ _ start u msg child_route_checked Child(proj1 Map)At Arg)as(en & Before & Entry & Ptr).
destruct(YblY _ _ _ _ _ _ _ _ creation_callers(proj1 Map)Entry Ptr)as(q & z & Early & [<-|[]] & Visit & Z & _).
destruct(Yfel _ _ _ _ start z msg create_route_checked Cre(proj1 Map)Visit Z)as(rt & Earlier & Rt & Word).
exact(YgZc start rt msg lower Map Constructors ltac:(lia)Rt Word).
- destruct(Yfel _ _ _ _ start u msg ordinary_route_checked Ord(proj1 Map)At Arg)as(rt & Earlier & Rt & Word).
exact(YgZc start rt msg lower Map Constructors ltac:(lia)Rt Word).
Qed.
End Q2J.

Module QA5.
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
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QeM Qdv Qbt Qat Qrv Qae QlA.
Import alignment.

Import Qde Qft Qap QDD QaQ QiH Qac QU QcQ.
Definition YeME(p:prog 64):=match p with
|Dec _ _ _(DecCall k One f _ _) =>bool_decide(k=strlit "child") && bool_decide(f=strlit "frame_new")
|_=>false end.
Example opening_entry_excludes_writers:forallb(YaE YeME YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_entry_excludes_setup:forallb(YaE YeME Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y3X {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start YfI s ->lower<=clock s ->Y7 s.
Proof.
intros M B U P At Bound.
refine(YkX YeME start s YfI lower opening_entry_excludes_writers opening_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma YX9 {F}(s t:state 64 F)v:
evaluate(YfI,s)=(Some(panSem.Return v),t) ->clock t<clock s.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & z & _ & Bind & ->).
exact(YYy _ _ _ _ _ _ _ _ Bind).
Qed.
Theorem YbmS {F}(start s t:state 64 F)body frame lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
(body=Ycl \/body=creation_body) ->reached QG.entry_call start body s ->
evaluate(body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
YG frame.
Proof.
intros M B U P Kind At Run Time.
assert(Origin:exists en opened,reached body s YfI en /\
evaluate(YfI,en)=(Some(panSem.Return(ValWord frame)),opened)).
{ destruct Kind as[->| ->].
- destruct(YgGU _ s s t frame(YN _ _(proj1 M)_ _ At) (reached_root _ _)Run)
as(en & opened & Reach & Call & _);exists en,opened;auto.
- destruct(Yied _ s s t frame(YN _ _(proj1 M)_ _ At) (reached_root _ _)Run)
as(mid & (en & opened & Reach & Call & _) & _);exists en,opened;auto. }
destruct Origin as(en & opened & Reach & Call).
pose proof(YBe _ _ _ _ Reach)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
pose proof(YX9 _ _ _ Call)as Strict.
pose proof(Yn _ _ _ _ _ _ At Reach)as Site.
destruct(Y3X start en(lower+1)M B U P Site ltac:(lia))
as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & End & _).
assert(Arena:YaHh en)by(exists fp,sp;auto).
destruct(YaPM _ _ _(YN _ _(proj1 M)_ _ Site)Arena Call)as(ptr & R & Record).
injection R as ->;exact Record.
Qed.
End QA5.

Module QYs.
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
Import QjZ QbD QKa QaC QY.
Definition Ya0I:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition Yhff k sh e:=match sh with One=>bool_decide(k=Ya0I) && YbKT e output_scratch|_=>false end.
Definition Yd0Y(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=Ya0I) && bool_decide(w=n2w 0)|_=>false end.
Lemma Yltz e:Yd0Y e=true ->e=YaXl Ya0I.
Proof.
unfold Yd0Y;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as(A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive system_phase:=unseen|captured|guarded.
Definition YgeZ phase k:=if bool_decide(k<>Ya0I /\k<>strlit "out")then phase else unseen.
Definition YeDg phase p:=if framed Ya0I p && framed(strlit "out")p then phase else unseen.
Definition capture_phase phase k sh e:=if Yhff k sh e then captured else YgeZ phase k.
Definition guard_phase phase e:=match phase with captured=>if Yd0Y e then guarded else unseen|_=>unseen end.
Definition YfcC phase f(args:list(exp 64)):=match args with[Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=Ya0I)then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint YaEE phase(p:prog 64):=match p with
|Dec k sh e q=>YaEE(capture_phase phase k sh e)q
|If g a b=>YaEE(guard_phase phase g)a &&YaEE unseen b
|Seq a b=>YaEE phase a &&YaEE(YeDg phase a)b
|While _ q=>YaEE unseen q
|DecCall _ _ f args q=>YfcC phase f args &&YaEE unseen q
|panLang.Call(Some(_,Some(_,(_,q))))f args=>YfcC phase f args &&YaEE unseen q
|panLang.Call _ f args=>YfcC phase f args
|_=>true end.
Definition system_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=YaEE unseen(fst(snd(snd d))).
Example all_system_releases_guarded:forallb system_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma Yhfh {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->YaEE unseen b=true.
Proof.
intros C(vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_system_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w capture sh q,reached root start(Dec Ya0I sh output_scratch q)capture /\
Ya capture(strlit "out")out /\Yj capture out 80=panSem.Word w /\Ya s(strlit "out")out /\Ya s Ya0I w /\(phase=guarded ->w<>n2w 0)end.
Lemma YgF9 phase(s u:state 64 F):
FLOOKUP(locals u)Ya0I=FLOOKUP(locals s)Ya0I ->
FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O(out & w & st & sh & q & At & K & Cell & Out & M & N);
exists out,w,st,sh,q;unfold Ya in *;rewrite L,O;auto 8.
Qed.
Lemma YhVl phase k sh e q(s:state 64 F)v:
reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->
observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(Yhff k sh e)eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key & ReadExpr);apply bool_decide_spec in Key;apply YcZJ in ReadExpr;subst k e.
destruct(Ye4 v(eq_sym Sh))as(w & ->);destruct(YJb _ _ _ _ V)as(out & O & Cell).
exists out,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold YgeZ;destruct(bool_decide _)eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(YgF9 phase s _);try exact Old;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma YlDm phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out & mark & capture & sh & q & R & K & Cell & O & M & _).
unfold guard_phase;destruct(Yd0Y g)eqn:Q;[|exact I];apply Yltz in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn[YaXl eval]in G;rewrite M in G;injection G as <-;discriminate On.
Qed.
Theorem Ylue p s:code start=Yi ->reached root start p s ->
exists phase,YaEE phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase & Check & Ob);pose proof(YN _ _ C _ _ Site)as Code;destruct H;cbn[YaEE]in Check.
+ exists(capture_phase phase x sh e);split;[exact Check|eapply YhVl;eassumption].
+ exists phase;apply andb_true_iff in Check;tauto.
+ exists(YeDg phase p);apply andb_true_iff in Check;split;[tauto|].
unfold YeDg;destruct(_ && _)%bool eqn:Kept;[apply andb_true_iff in Kept as(K & O)|exact I].
apply(YgF9 phase s u);[exact(Ybl _ _ K _ _ _ H I)|exact(Ybl _ _ O _ _ _ H I)|exact Ob].
+ apply andb_true_iff in Check as(A & B);destruct(negb _)eqn:On.
* exists(guard_phase phase g);split;[exact A|exact(YlDm _ _ _ _ H On Ob)].
* exists unseen;exact(conj B I).
+ exists unseen;split;[exact(Yhfh s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact(Yhfh s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
End Observed.
Theorem YiYW {F} (start s:state 64 F)scratch frame:
code start=Yi ->reached QG.entry_call start(Y0g(strlit "scratch_release")(Yabx system_pair))s ->
pair_words system_pair s scratch frame ->scratch<>n2w 0 /\
exists out capture sh q,reached QG.entry_call start(Dec Ya0I sh output_scratch q)capture /\
Ya capture(strlit "out")out /\Yj capture out 80=panSem.Word scratch /\Ya s(strlit "out")out /\Yj s out 88=panSem.Word frame.
Proof.
intros C Site(M & out & O & Fm);destruct(Ylue start _ s C Site)as(phase & Q & Ob).
destruct phase;try discriminate Q;destruct Ob as(p & mark & st & sh & q & At & K & Cell & P & Local & NZ).
unfold Ya in M,O,P,Local;change(FLOOKUP(locals s)Ya0I=Some(ValWord scratch))in M;rewrite M in Local;injection Local as <-.
rewrite O in P;injection P as <-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End QYs.

Module QbM7.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbB QlA QbG QBB Qabe QYs QjZ QY QBU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Example system_mark_definition:
Yon=Dec(strlit "system_mark")One output_scratch Yd0Z.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:
Ydb8=Dec(strlit "system_ret_n")One(panLang.Load One(Yb9i 48))Ybab.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:
exists g,YcDd=If g Ydb8 panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:
exists q,Yd0Z=Seq YcDd(panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma YemD {F} key sh e p(s t:state 64 F):
child_run(Dec key sh e p)s p t ->
exists value,eval s e=Some value /\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma Yfw2 {F} g l r p(s t:state 64 F):
child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque Yon Yd0Z YcDd Ydb8 Ybab.
End QbM7.

Module QaUq.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbB QlA QbG QBB Qabe QYs QjZ QY QBU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QbM7 QbJ QeM Qbt QaP Qam.
Local Opaque Yon YeX Yapu Yat7 Ybe.

Lemma Ybn2 {F} key shape f args tail(s t:state 64 F)p:
child_run(DecCall key shape f args tail)s p t ->
(exists ls rt,QJ.entry_call s f args p ls rt /\t=set_locals ls(dec_clock s)) \/
(exists body ls rt value returned,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\
p=tail /\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:Yapu<>Ybe.
Proof. vm_compute;discriminate. Qed.
End QaUq.

Module QcCs.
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

Import Qb1M QbM7 QaUq QbJ Qabe QjZ QaP.

Example retention_keeps_scratch_mark:framed(strlit "system_mark")Yat8=true.
Proof. vm_compute;reflexivity. Qed.
End QcCs.

Module QYW.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbB QlA QbG QBB Qabe QYs QjZ QY QBU.
Import QbM7 QbJ QeM Qbt QaP Qam.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Import Qb1M QbJ Qabe QjZ QaP.
Import QbM7 QcCs QaUq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ylyu {F} (start before:state 64 F)out scratch:
code start=Yi ->reached QG.entry_call start Ybab before ->
Ya before(strlit "out")out ->Ya before(strlit "system_mark")scratch ->
exists captured,reached QG.entry_call start Yon captured /\
clock before=clock captured /\ memory before=memory captured /\Ya captured(strlit "out")out /\Yj captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len & Guard & SeqC & Declaration).
destruct(Yks _ _ _ _ _ Len Code At eq_refl)as(a & PA & XA).
destruct(Yks _ _ _ _ _ Guard Code PA eq_refl)as(b & PB & XB).
destruct(Yks _ _ _ _ _ SeqC Code PB eq_refl)as(c & PC & XC).
destruct(Yks _ _ _ _ _ Declaration Code PC eq_refl)as(d & PD & XD).
rewrite system_len_definition in XA.
rewrite system_mark_definition in XD.
destruct system_guard_definition as(g & B);rewrite B in XB.
destruct system_guard_sequence as(q & D);rewrite D in XC.

destruct(YemD _ _ _ _ _ _ XA)as(len & _ & ->).
pose proof(Yfw2 _ _ _ _ _ _ XB)as Same;subst a.
destruct(seq_child_cases _ _ _ _ _ XC)as[[_ ->]|[Impossible _]].
2:{ rewrite B in Impossible;discriminate. }
destruct(YemD _ _ _ _ _ _ XD)as(mark & Read & ->).
unfold Ya in O,S;cbn[set_var set_locals locals]in O,S;rewrite !FLOOKUP_UPDATE in O,S;injection S as Mark;subst mark.
destruct(YJb _ _ _ _ Read)as(ptr & Ptr & Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out))in O.
unfold Ya in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.

Theorem YltE {F} (start mark:state 64 F)out:
code start=Yi ->reached QG.entry_call start Yon mark ->
Ya mark(strlit "out")out ->
exists entry returned before,
reached QG.entry_call start Ybe entry /\
evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start YeX before /\
Ya before(strlit "out")out /\ clock before=clock returned /\
evaluate(Ybk,before)=(None,mark) /\memory before=memory returned /\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as(Inc & SeqC & Bind).
destruct(Yks _ _ _ _ _ Inc C At eq_refl)as(before & P0 & X0).
destruct(Yks _ _ _ _ _ SeqC C P0 eq_refl)as(cont & P1 & X1).
destruct(Yks _ _ _ _ _ Bind C P1 eq_refl)as(call & P2 & X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0)as[[Bad _]|[_ Incorporated]].
{ unfold Ybk in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached QG.entry_call start Ybk before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct system_binding_shape as(args & Shape);rewrite Shape in X2.
pose proof(YN _ _ C _ _ P2)as CallCode.
destruct(Ybn2 _ _ _ _ _ _ _ _ X2)as[(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L)as Eq.
exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look)as ->.
unfold Ya in Out;rewrite(Ybl(strlit "out")Ybk eq_refl _ _ _ Incorporated Logic.I)in Out.
cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem Ylug {F} (start s:state 64 F)scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(YahH system_pair)s ->
YC QG.entry_call start(clock s+1) ->
YB QG.entry_call start(clock s+1) ->
eval s(Yabx system_pair)=Some(ValWord scratch) ->
eval s(YajJ system_pair)=Some(ValWord frame) ->

exists out entry returned incorporated finish,
reached QG.entry_call start Ybe entry /\
evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start YeX incorporated /\
Ya incorporated(strlit "out")out /\clock s<=clock finish /\clock incorporated=clock returned /\
evaluate(Ybk,incorporated)=(None,finish) /\
memory incorporated=memory returned /\globals incorporated=globals returned /\
Yj finish out 80=panSem.Word scratch /\Yj finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(YkMH start s M B At Prior Saved)
as(before & out & entry & returned & Entry & Run & Time & Parent & CopySite & Copy & Out & OutS & Keep).
destruct(YdK1 system_pair s scratch frame S Fm)as(Mark & p & P & Cell).
unfold Ya in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:Ya before(strlit "system_mark")scratch).
{ unfold Ya in Mark|-*;rewrite <-(Ybl _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy)as CopyClock.
destruct(Ylyu start before out scratch(proj1 M)Parent Out SavedMark)
as(finish & Cap & Tm & Mem & OutFinish & Field).
destruct(YltE start finish out(proj1 M)Cap OutFinish)
as(en & ret & inc & En & Body & IncAt & BoundOut & SameClock & IncRun & Memory & Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold Yj in *;rewrite <-Mem,<-(Keep 88(or_intror eq_refl));exact Cell.
Qed.
End QYW.

Module QiW.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.

Import QdF Qfo.
Local Opaque evaluate Yi.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).

Import Qax.
Local Abbreviation YaiT := (Yh guestFn_update_builder_from_tx).
Definition YhRl:=map strlit["htab_item";"memeq";"u256_eq"].


Definition Yvy(names:list mlstring)f:=existsb(fun name=>bool_decide(f=name))names.




Example builder_decl:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(YaiT,One)).
Proof. vm_compute;reflexivity. Qed.
End QiW.

Module QZb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qah Qjb QbJ ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in
grow_preparation 24[strlit "incorporate_tx_into_block"].
End QZb.

Module Qt2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfI Qag Qac Qfo QJ Qaf QN QT QG QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YawI(p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma Yb29 {F} root(s:state 64 F)a p:YawI p=true ->Yctq root s a p.
Proof.
destruct p;cbn[YawI];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;injection Call as <- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree(depth:nat)(name:funname):bool:=
if writer name then true else match depth with
|O=>false
|S k=>match FLOOKUP Yi name with
|Some(_,(body,_))=>effect_body YawI(fun _ _=>false)(returning_tree k)body
|None=>false end end.
Lemma Yb9s {F} root(s:state 64 F)a:
code s=Yi ->YaKn root s a writer ->
forall depth,YaKn root s a(returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;
cbn[returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(YaGb root s a C YawI(fun _ _=>false)(returning_tree d)
IH(Yb29 root s a)ltac:(intros;discriminate)p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import QdF QpY.
End Qt2.
