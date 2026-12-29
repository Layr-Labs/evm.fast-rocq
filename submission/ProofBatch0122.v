From Candidate Require Import ProofBatch0098 ProofBatch0121 ProofBatch0054 ProofBatch0000 ProofBatch0004 ProofBatch0072 ProofBatch0025 ProofBatch0059 ProofBatch0009 ProofBatch0014 ProofBatch0085 ProofBatch0018 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0013 ProofBatch0058 ProofBatch0063 ProofBatch0095 ProofBatch0096 ProofBatch0090 ProofBatch0100 ProofBatch0097 ProofBatch0075 ProofBatch0040 ProofBatch0006 ProofBatch0002 ProofBatch0062 ProofBatch0012 ProofBatch0089 ProofBatch0051 ProofBatch0057 ProofBatch0047 ProofBatch0011 ProofBatch0044 ProofBatch0055 ProofBatch0073 ProofBatch0022 ProofBatch0021 ProofBatch0035 ProofBatch0037 ProofBatch0107 ProofBatch0077 ProofBatch0083 ProofBatch0070 ProofBatch0042 ProofBatch0084 ProofBatch0046 ProofBatch0056 ProofBatch0080 ProofBatch0101 ProofBatch0034 ProofBatch0001 ProofBatch0076 ProofBatch0053 ProofBatch0092 ProofBatch0010 ProofBatch0028 ProofBatch0032 ProofBatch0003 ProofBatch0029 ProofBatch0068 ProofBatch0067 ProofBatch0086 ProofBatch0064 ProofBatch0082 ProofBatch0091 ProofBatch0069 ProofBatch0065 ProofBatch0081 ProofBatch0116 ProofBatch0119 ProofBatch0023 ProofBatch0036 ProofBatch0117 ProofBatch0118 ProofBatch0099 ProofBatch0026 ProofBatch0043 ProofBatch0052 ProofBatch0049 ProofBatch0120 ProofBatch0110 ProofBatch0106 ProofBatch0108 ProofBatch0066 ProofBatch0038 ProofBatch0041 ProofBatch0078 ProofBatch0111.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QcLq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QME QUv QN7 QcLh QaF QQ Qbm QjV Qao Qjh QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Definition Yi5Q ev(p:prog 64):=forall(s x:S)site args,
mapped s ->YF s ev ->lreach p s site x ->YN site(strlit "account_deployable")args ->
gas_step s x ev/\YY8 s x/\args=QUv.YnO.

Lemma Yi5R ev k sh e q:~YgaY k ->Yi5Q ev q ->Yi5Q ev(Dec k sh e q).
Proof.
intros Ne Q s x site args M Act Route Here.
destruct(YlP _ _ _ _ _ _ _ Route)as[[->_]|(v&_&_&Rest)];[contradiction|].
destruct(Q(set_var k v s)x site args M Act Rest Here)as(G&L&A).
split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma Yi5S ev p q:Ygab ev p ->hasc(strlit "account_deployable")p=false ->
Yi5Q ev q ->Yi5Q ev(Seq p q).
Proof.
intros Gas Free Q s x site args M Act Route Here.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&Run&Rest)]];[contradiction| |].
- exfalso;exact(YgA _ _ _ _ _ _ L Here Free).
- destruct(Gas s u None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Au:YF u ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q u x site args(YQ _ _ _ _ Run M)Au Rest Here)as(H&L&E).
exact(conj(Ygaa _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))E)).
Qed.

Theorem Yi5T ev:Yi5Q ev Yi4w.
Proof.
apply Yi5R;[unfold YgaY;intros[H|H];discriminate H|].
apply Yi5S.
- apply gas_if,Ygaf;[apply Ygad;unfold YgaY;intros[H|H];discriminate H|apply Ygac].
- vm_compute;reflexivity.
- apply Yi5R;[unfold YgaY;intros[H|H];discriminate H|].
apply Yi5R;[unfold YgaY;intros[H|H];discriminate H|].
apply Yi5S;[apply Ygae;vm_compute;reflexivity|vm_compute;reflexivity|].
change(Yi5Q ev(DecCall(strlit "deployable")One(strlit "account_deployable")QUv.YnO panLang.Skip)).
intros s x site args M Act Route Here.
destruct(YgU _ _ _ _ _ _ _ _ Route)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+split;[split;[reflexivity|split;[reflexivity|split;[reflexivity|auto]]]|split;[unfold YY8;intros;reflexivity|exact(eq_sym(proj2 Here))]].
+exfalso;exact(YgA _ _ _ _ _ _ Rest Here eq_refl).
Qed.
End QcLq.

Module QcLr.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbbT QUv QT QcLp Qke QcLc QcLd QcLL QcLq QcLh QcLg QaJ Qbr QQ QbT Qab Qai QjV QJ Qjh Qaa QN Qa2 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Lemma Yi5U input ctxt s0 k lower(a u s:S)ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YgH s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped s ->Yi4s s ev ->
YSV(before_mark gc_m2 YgH)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yi5O input ctxt s0 k lower w z b l ty val D U P
(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)
(Yi4u s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in*.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &_&_&_&_&_&child&_&Active).
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T child q x site args Mq Active Rest Here)as(G&Names& ->).
apply Yi4j.
exact(Yi4v x(strlit "account_deployable")p ls rt(Yh guestFn_account_deployable)
Mx(Yi5P q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
Qed.
End QcLr.

Module QZs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qmw QaA Q9v QkP Qxg Q7r QbVz QbNb Qef QbbJ QbbK QPx Qb1I Qbd QY QT QU QZ Qap QaF QgL QaH Qsz QQ Qfv Qbb Qab QVg Qbs Qao QJ Qac Qag Qb9 QXy Qaij QaI QN Qas QaQ Qad Qbt QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yi5V {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
YdR s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->Yd5 s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->
Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y69 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybl s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yet s bs pl rows n bo arr tx log builder msg fence first ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I&O)E D B;exact(conj(Yim s t bs pl rows n bo arr tx log builder msg fence first I E D B)(YdfK s t bs msg E O)).
Qed.

Lemma Yi5W(s:S):ga_rt s ->Y5T s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&R&K&A).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact(conj R(conj(or_introl K)A)).
Qed.

Lemma YKf op(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:
YH ev ->Yl h=Yl s ->
Yam s bs pl rows n bo arr tx log buf msg fence first ->
YcB bs tx msg fence first s ev ->(op=241 ->Yln s pre ev msg) ->
(forall pm addr,Yj s ev 112=panSem.Word pm ->Yj s pm 32=panSem.Word addr ->Ycv bs tx msg fence first s addr ->Ycv bs tx msg fence first pre addr) ->
exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0D ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj pre pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first pre addr.
Proof.
intros(Lo&Hi&_)E Tables(pm&addr&Ptr&Field&Key&Loc)Cells Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:op=241 ->Yj pre pm 32=Yj s pm 32).
{ intro Call;destruct(Cells Call)as(Low&High);destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yj in*;rewrite(f_equal memory E:memory h=memory s).
refine(conj Ptr(conj _(conj Field(conj(fun E=>eq_trans(Cell E)Field) (Pass pm addr Ptr Field Key))))).
destruct Loc as[->|Top].
- pose proof(Tables)as(hp&_&_&_&_&_&Hp&_&_&_&Msg&Fit&_).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply YdFA;lia|right;lia].
Qed.

Lemma Yi5X op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
reached(YeA op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0D ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->
exists addr,Ycv bs tx msg fence first x addr/\Ya(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Safe&Old&New&Key).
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
specialize(New eq_refl);unfold Yj in New;rewrite New in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
exists addr;split;[exact Key|].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Lemma Yi5Y op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
reached(YeA op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0D ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->Y5T(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5X op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YQ2 x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Arg.
Qed.
End QZs.

Module QcLs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY QT QAT QZ Qap QbU Qbu QaF Qh3 QaU QQ QA1 QVz QjR QJ QN QeV QbX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Opaque evaluate guestAst Yi.

Definition creation_cells {F}(x z:state 64 F)ev:=
Y7J x z ev/\Yj z ev 112=Yj x ev 112.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.

Lemma Yi5Z i:i<280 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_pop(x z:state 64 F)args p ls rt rr:
mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->creation_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QAT.YeXf)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YCi en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yj;apply W;apply Yi5Z;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi5L ev Fe a 16 Low);lia.
- pose proof(YOG en z tag ex(proj1 M)Body)as Eq.
split;[exact(YQJ x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.

Lemma creation_charge(x z:state 64 F)args p ls rt rr:
mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->creation_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbNC(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YQJ x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi5N ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yj;set(addr:=(ev+n2w 112)%w).
assert(Safe:YeW(Yh guestFn_charge_gas)en addr).
{ apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 M)Ev(YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl).
intros i In;apply Yi5Z;cbn in In;intuition lia. }
exact(YgR(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
End QcLs.

Module QcLt.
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

Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw QJj QbbL Qbty Qch Qb1I Qo2 QJs QyK QY QT QcLs Qkd Qh2 QZ Qap Qbr QaF Qx6 QQb QaU QXU QpW Qyx QQ QeF Qi7 Qab QA1 Qao QJ Qag QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma Yi5a {F}(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
creation_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).

destruct(Ypm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdFA;lia|apply YdFA;lia].
- unfold Yj;apply High;try(apply(Yi5Z ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi5b {F}(x y z:state 64 F)ev:
creation_cells x y ev ->creation_cells y z ev ->creation_cells x z ev.
Proof. intros(A&B)(C&D);exact(conj(Y93 x y z ev A C)(eq_trans D B)). Qed.

Definition Yi5c f:=YhDW f||bool_decide(f=strlit "extend_memory").
Definition Yi5d:=before_mark account_mark(creation_prefix false).
Example account_initial_checked:Yj3(fun _=>false)(effect_function Yi5c 5)Yi5d=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi5e {F}(start e y:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
rjbL e ev rec e ->evaluate(Yi5d,e)=(None,y) ->creation_cells e y ev/\rjbL e ev rec y.
Proof.
intros Cs Root M Fe Gap Ie Run.
set(o:=e).
set(Q:=fun x=>rjbL e ev rec x/\creation_cells e x ev).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E D B(I&L);split;[exact(rjbL_data e x z ev rec E I)|].
apply(Yi5b e x z ev L);split;[exact(YQJ x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]. }
assert(I0:Q e)by exact(conj Ie(conj(YQJ e e ev eq_refl eq_refl eq_refl)eq_refl)).
enough(Post:Q y)by exact(conj(proj2 Post)(proj1 Post)).
refine(YAa Yi5d e Q T _(YoW _ _ Q T Yi5c _ M 5)M(fun _=>false)_ _ account_initial_checked e None y(reached_root _ _)I0 Run Logic.I).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(YgI account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)e)At Here)as(q&A&Hq).
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root A Hq)as(w&V&Hw).
split;[exact(YFm start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)|].
exact(Yi5b e x z ev Len(Yi5a start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)). }
unfold YhDW in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi5b e x z ev Len(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi5b e x z ev Len(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros;discriminate.
Qed.

Lemma Yi5f {F}(start e x:state 64 F)ev rec site args:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->
reached(creation_prefix false)e site x ->YN site(strlit "get_account")args ->
creation_cells e x ev/\YF x ev.
Proof.
intros C Reach M Fe Gap I At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Qb1I.binding_spine_path account_mark YgZY YWS _(proj1 YgZZ)e x site(proj1 M)At Site)as Path.
destruct(YfH _ _ _ _ _ Path)as(t&Run&Same).
destruct(Yi5e start e t ev rec C Reach M Fe Gap I Run)as(Fx& ((Sx&_) &_)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
- apply(Yi5b e t x ev Fx);split.
+refine(YQJ t x ev(eq_sym Same)_ _).
*rewrite D,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
*rewrite B;exact(QQb.reached_byte_order _ _ _ _ At).
+unfold Yj;rewrite(f_equal fst Same:memory t=memory x);reflexivity.
- unfold YF;rewrite<-(f_equal snd Same:globals t=globals x);exact(proj1(proj1 Sx)).
Qed.
End QcLt.

Module QcLu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qmw QaA Q9v QkP Qxg Q7r QbVz QbNb Qef QbbJ QbbK QPx Qb1I Qbd QY QT QU QZ Qap QaF QgL QaH Qsz QQ Qfv Qbb Qab QVg Qbs Qao QJ Qac Qag Qb9 QXy Qaij QaI QN Qas QaQ Qad Qbt QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.


Import QZs QcLt QbfD QJj Q5v QA1 QpW QG.

Lemma Yi5g(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->
mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->Y5T(set_locals ls(dec_clock x)).
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter.
destruct(Yi5f start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKf 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylm bs tx msg fence first h x addr Pass))
as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjJ h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YQ2 x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcLu.

Module QcLv.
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
Import Qeb QaA Qbd QY QT QU Qno QZ QaH Qd5 QQ Qac Qoh Qbj QaI QN Qaq Qas QaQ Qad Qbt QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 

Import Qly QeP Qcp Qb9 Qb8n QrX Qa5.

Definition Yi5h {F}(s t:state 64 F)msg:=YjK s msg 152 ->YjK t msg 152.

Lemma Y4k {F}(s t:state 64 F)msg:
Yl t=Yl s ->Yi5h s t msg.
Proof.
intros Frame L hp Ptr.
destruct(L hp ltac:(change(Yo(Yl s)hp);rewrite<-Frame;exact Ptr))as(r&Cell&Row).
exists r;split.
- exact(eq_trans(f_equal(fun x=>Yj x msg 152)Frame)Cell).
- exact(YhG s t hp r(f_equal memory Frame)(f_equal memaddrs Frame)(f_equal be Frame)Row).
Qed.

 
Lemma Yi5i {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->Yj t msg 152=Yj s msg 152 ->
(forall r b len a,List.In r warm ->YZ r b len ->YB b len a ->memory t a=memory s a) ->
Yi5h s t msg.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_)
(top&os&fs&ws&P&_&_&_&_&_&_&_&_&_&_&_&Ws&G&_)D B Field Keep Init h Ptr.
pose proof(Yc0 t h top Ptr P)as Eq;subst top.
destruct(Init hp H)as(r&S&Tr).
destruct(Ybl _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))
as(pr&q&po&Eq& (_&Slot) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
change(Yj s msg 152=Word(Yx q))in Slot;rewrite S in Slot;injection Slot as Same.
pose proof(Ya7 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q I))Same)as Id;subst q.
pose proof(Yep s t hp r Tr D B(fun b len a=>Keep r b len a Iq))as Post.
destruct(Ybl _ _ _ _(Build_record_table 152 20 24 4)Ws(or_introl eq_refl))
as(pre&item&rest&E& (_&Cell) &_).
change(Yj t msg 152=Word(Yx item))in Cell;rewrite Field,S in Cell;injection Cell as Adr.
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;right;rewrite E;apply in_elt).
pose proof(proj1(proj1 G item It))as Ready.
pose proof(Ya7 t hp h r item(proj1 Post)Ready Adr)as Id;subst item.
exists r;exact(conj(eq_trans Field S)(conj Ready(proj2 Post))).
Qed.

Lemma Yi5j {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yi5h s t msg.
Proof.
intros(h&old&fresh&warm&L)T Ptr D B K.
pose proof(Yc0 s hp h Ptr(proj1 L))as Eq;subst h.
refine(Yi5i s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L T D B _ _).
- destruct L as(_&_&_&BT&TF&FM&Top&Fit&_).
unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r b len a I Seg Cell.
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&G&_).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r b len G Ir Seg)as Low.
destruct(proj1(proj1 G r Ir))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YB in Cell;apply K;lia.
Qed.
End QcLv.

Module QcLw.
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
Import Qeb QaA Qbd QY QT QU Qno QZ QaH Qd5 QQ Qac Qoh Qbj QaI QN Qaq Qas QaQ Qad Qbt QaW QcLv Qb8A Qa5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition Yi5k {F}(s t:state 64 F)(tx msg:word 64):=
(forall off,off+8<=176 ->Yj t msg off=Yj s msg off) /\Yi5h s t msg.
Lemma Yi5l {F}(s t:state 64 F)tx msg:
Yl t=Yl s ->Yi5k s t tx msg.
Proof. intros Eq;split;[|exact(Y4k s t msg Eq)]. intros off _;exact(f_equal(fun x=>Yj x msg off)Eq). Qed.
Lemma Yi5m {F}(s u t:state 64 F)tx msg:
Yi5k s u tx msg ->Yi5k u t tx msg ->Yi5k s t tx msg.
Proof. intros(A&L)(B&R);split;[|exact(fun H=>R(L H))]. intros off I;exact(eq_trans(B off I)(A off I)). Qed.
Lemma Yi5n {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yi5k s t tx msg.
Proof.
intros R0 R1 H0 D B K;split;[revert R0 R1 H0 D B K|exact(Yi5j s t bs pl rows n bo arr tx log builder msg fence first hp R0 R1 H0 D B K)].
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte Keep.

unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
intros off Fit0;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yi5o {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/
exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh/\Yan s tx(record_offset spec)(Yx item)) ->
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "t")(Yx item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Yi5k s t tx msg.
Proof.
intro Layout;pose proof Layout as(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
intros Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|(spec&_&_&I&_)];apply in_or_app;left;apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Ykj en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfg _ _)(proj2(proj1 Group item In))b len Ob)Cell). }

assert(Fields:forall off,off+8<=176 ->Yj t msg off=Yj s msg off).
{ intros off Bound;unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Fields|].
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi5i s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout Post _ _(Fields 152 ltac:(lia))_).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
- change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
- intros q b len a Iq Seg Cell.
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
assert(Ne:Yx item<>Yx q).
{ refine(Yf2T(old++fresh)warm item q ND _ Iq).
destruct Where as[Old|(spec&_&_&J&_)];apply in_or_app;auto. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell).
Qed.
Lemma Yi5p {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset spec)name,s)=(None,t) ->
Yi5k s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member Off M A Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot A Run)
as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yi5o s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.

Lemma Yi5q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yi5k s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post M Run.
pose proof Lay as(_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
refine(Yi5o s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QcLw.

Module QcLx.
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
Import Qjl QwP Qeb QaB Qhh QbXj QHK QbMa Qef QbYZ QCe Qb6 QbhE QbbV QYi Qcw Qar QT QU QcLw Qan Q1c Qaj QUm Qg6 QgL QOd Qr2 QQ QbT Qa8 QsN QnT QMe Q47 Qab Qai QiL QJ Qaiw QeI Qgr Qac Qnx Qaa Qbj QaI QMy QN QG Qaz QaQ Qad Qbp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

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
Import SourceSemantics Parameters.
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
Import Parameters.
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
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).

Definition Yi5r(s t:state 64 F):=RM t/\Yi5k s t tx msg.
Lemma Yi5s(s t:state 64 F):RM s ->Yl t=Yl s ->Yi5r s t.
Proof. intros R E;exact(conj(proj1(YfxU bs pl rows n bo arr tx log builder msg fence first s t R E))(Yi5l s t tx msg E)). Qed.
Lemma Yi5t(s u t:state 64 F):Yi5r s u ->Yi5r u t ->Yi5r s t.
Proof. intros(_&A)(B&C);exact(conj B(Yi5m s u t tx msg A C)). Qed.
Lemma Yi5u(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi5r s t.
Proof. intros A B H D E Keep;exact(conj B(Yi5n s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma Yi5v phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
Yi5r s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(YfxX bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(Yi5p s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key
R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=Yi5r.
Local Abbreviation Move:=Yi5s.
Local Abbreviation Join:=Yi5t.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma Yi5w(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(Yi5q mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma Yi5x(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmO(Yh guestFn_get_account_optional)).
destruct(YaD(YdX 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yi5v true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(Yi5v false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yi5w marked last key value AtBlock(proj1 C)BlockZ
(YDr mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.

Theorem Yi5y input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yi5r bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(Yi5r bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(Yi5s bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Yi5t bs pl rows n bo arr tx log builder msg fence first s u v A
(Yi5s bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Yi5t bs pl rows n bo arr tx log builder msg fence first s u v A
(Yi5u bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(Yi5t bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(Yi5x bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(Yif s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(Yi5u bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
Theorem Yi5z input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,Ye2 s tx 8 20 key ->Ye2 s bs 72 20 key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yi5r bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yi5r bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Yi5t HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y77 bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run(Yi5s bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(Yi5s bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(Yi5p x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(Yi5q x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(Yi5u bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem Yi60 input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->w2n YG<=w2n bs ->
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->YbW s bs tx ->
Yaj bs tx ->Ya s(strlit "addr")target ->Ycb s bs tx msg fence first target ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\YfO t tx buf/\YbW t bs tx/\
Yb6 s t bs tx msg fence first/\Yi5k s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YfO u tx buf/\YbW u bs tx/\
Yb6 s u bs tx msg fence first/\Yi5k s u tx msg).
change(R t).
refine(YLL input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)
(conj Tables(conj C(conj Idx(conj(fun _ V=>V)(Yi5l s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu&Own&Rec).
exact(conj(Ycl u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)
(conj(Yi3 u v _ _ E Cu)(conj(YdM u v _ _ E Iu)
(conj(fun X H=>Ya1 u v bs tx msg fence first E X(Own X H))
(Yi5m s u v tx msg Rec(Yi5l u v tx msg E)))))).
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu&Own&Rec)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YH0 u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Ydbp u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+split;[exact(YddS u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(Yxt u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(Yi5m s u v tx msg Rec(Yi5n u v bs pl rows n bo arr tx log builder msg fence first hp Ru
(YH0 u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)Hb(table_memory_domain _ _ _ _ HF)
(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re&Ce&Ie&Own&Rec)OptRun.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(Qaa.Yn _ _ _ _ _ _ At Reach)as Site.
destruct(Yk3 en bs tx msg fence first target(Yb9 s en _ _ _ _ _ _ Own Mode)Ie)as(Tx&Bl).
destruct(Ygp4 input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia)Sponge ltac:(unfold Yaj in Order;lia) (conj Re(conj Ce Ie))Tx Bl(AddrP target Addr)OptRun)
as(Rl&Cl&Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+intros X H;exact(YgaM input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re X(Own X H)).
+exact(Yi5m s en last tx msg Rec(proj2(Yi5z input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yi61 input ctxt initial k(c z:S)key lower bs pl rows n bo arr tx log builder msg fence first v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot(Yh guestFn_get_account)c ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
YdR c bs pl rows n bo arr tx log builder msg fence first ->
Ya c(strlit "addr")key ->Ycv bs tx msg fence first c key ->
w2n YG<=w2n bs ->Yaj bs tx ->
evaluate(Yh guestFn_get_account,c)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yb6 c z bs tx msg fence first/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\Yi5k c z tx msg.
Proof.
intros D boot Into U P Ic Addr Key Floor Order Call Time.
destruct Key as[Key|Created].
2:{ destruct(Yi60 input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor(proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic))Order Addr Created Call)
as(Post&Cache&Ix&Pass&Records).
exact(conj Pass(conj(conj Post(conj Cache Ix))Records)). }
assert(Mode:Yd5 c bs tx key).
{ destruct Key as[Low|Hi];[exact(YoN c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
destruct(YfZ c bs tx key Ix Mode)as(Tx0&Bl0).
split.
{ intros owns X;exact(proj1(YgUP input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R owns X)). }
split;[exact(Y9v input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order Addr Mode Call)|].
exact(proj2(Yi5y input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R)).
Qed.
End QcLx.

Module QcLy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QRD Qef Qb6 QY QcLs QrX Qan QZ Qap QaF QgL QakJ Quo Qme Qd5 QA1 Q5v Qac QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section Live.
Context(ev bs pl rows n bo arr tx log msg fence first:word 64).

Definition Yi62 builder(x:S):=
YdR x bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev.

Lemma Yi63 builder(x z:S):
Yl z=Yl x ->Yi62 builder x ->Yi62 builder z.
Proof.
intros E(I&T).
exact(conj(Yfo x z _ _ _ _ _ _ _ _ _ _ _ _ E I)
(YfT bs tx msg fence first x z ev E T)).
Qed.

Lemma Yi64 builder(x z:S):YF x ev ->YF z ev ->
creation_cells x z ev ->Yi62 builder x ->Yi62 builder z.
Proof.
intros Ex Ez(Outer&Slot) (Idx&Target).
destruct(YBE x z ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
exact(conj(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first x z
(conj Ex Idx)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A))))
(Ygiz bs tx msg fence first x z ev Pass Cells Slot Target)).
Qed.

Lemma Yi65 builder(x z:S)hp stop:
YH ev ->w2n YG<=w2n bs ->
fresh_output x z hp stop ->Yi62 builder x ->Yi62 builder z.
Proof.
intros Fr Floor Out((RM&Cache&Idx) &Target).
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc0 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor
(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(YqN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(YdgH x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(YZl x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
refine(Ygiz bs tx msg fence first x z ev _ _ _ Target).
+intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ A=>A)).
+split.
*pose proof L as(_&_&_&_&_&_&Top&FH&_).
apply Keep;right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros a Above;apply High;lia.
+unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Live.
End QcLy.

Module QcLz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QJj Qhh QbfD Qef Qb6 QT QU QcLt Qap QgL QpW QQ QA1 QZs QVg Q5v Qao QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yi66(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->
mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
let c:=set_locals ls(dec_clock x)in
exists key,Ya c(strlit "addr")key/\Ycv bs tx msg fence first c key/\YGd true c tx key.
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter c.
destruct(Yi5f start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKf 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylm bs tx msg fence first h x addr Pass))
as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjJ h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

exists addr;split;[exact Addr|split;[|exact(readable_frame true x c tx addr eq_refl Phase)]].
destruct Key as[A|Created];[left;exact A|right].
exact(Yb9 x c bs tx msg fence first addr(Ya1 x c bs tx msg fence first eq_refl)Created).
Qed.
End QcLz.

Module QcM0.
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
Import QbcV QbcW QbcX QbcZ Qbca QT QU Qbf Qan Qdy QaO Qex Qcb Qaw Qfo QN Qasn Qad Qam Qae.

Import Qbcb QbcB Qbc7 Qbc6 QJj QbcC QRD QpW QbNG QFs QtM Qav Qab Qap QkE QQ QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).

Definition Yi67(fn:decl 64):Prop:=
forall(e z:S)hp stop ret,
mapped e ->Scratch e ->Yo e stop ->aligned 3 stop ->
w2n hp+24<=w2n stop ->w2n stop<=w2n Yz ->
Ya e(strlit "out")hp ->
evaluate(Yh fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.

Theorem Yi68:Yi67 guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Y56(Y0p hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygcp e z stop hp Yc8 Yc7
YG ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(Y0p hp a)in A;unfold Y0p in A;lia)
ltac:(intros a A D;change(Y0p hp a)in A;unfold Y0p in A;unfold Yny in D;lia)
ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygci e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,Y0p hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y0p in Keep;change(w2n Yz)with scratchStart in*;intros;apply Keep;lia.
Qed.

Theorem Yi69:Yi67 guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Y56(Y0p hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygd4 e z stop hp Yc8 Yc7
YG ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(Y0p hp a)in A;unfold Y0p in A;lia)
ltac:(intros a A D;change(Y0p hp a)in A;unfold Y0p in A;unfold Yny in D;lia)
ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygci e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,Y0p hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y0p in Keep;change(w2n Yz)with scratchStart in*;intros;apply Keep;lia.
Qed.

Lemma Yi6A {F}(x y o:state 64 F)ev rec hp stop:
YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap HF(Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(fresh_globals _ _ _ _ HF)as G;pose proof(fresh_high _ _ _ _ HF)as Hi.
pose proof(fresh_old _ _ _ _ HF)as Hb;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(YeV x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YBZ o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(fresh_new _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(fresh_span _ _ _ _ HF)as Span;change(w2n Yz)with scratchStart in Span.
unfold YbI;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.


Lemma Yi6B(h:S)ev rec second:
mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_prefix second)h(rjbL h ev rec).
Proof.
intros M Layout Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(Yi6A x z h ev rec hp(Yab hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc h en second _ M Layout Visit)as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygbp x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End QcM0.

Module QcM1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc6 QJj QyK QcLt QeF QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

 
Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=
match args with
|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.

Definition output_pair k size f args tail:prog 64:=
DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).

Definition Yi6C(second:bool)f:=Yi5c f||(negb second&&bool_decide(f=strlit "get_account")).
Fixpoint sender_pair second(fuel:nat) (q:prog 64):bool:=

match fuel,q with
|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>
bool_decide(g=strlit "alloc") &&fills_output k size f args&&
Yj3(sender_pair second n)(effect_function(Yi6C second)5)tail
|_,_=>false end.




Lemma Yi6D second n q:
sender_pair second n q=true ->
exists fuel k size f args tail,n=S fuel/\q=output_pair k size f args tail/\
fills_output k size f args=true/\
Yj3(sender_pair second fuel)(effect_function(Yi6C second)5)tail=true.
Proof.
destruct n as[|n];cbn[sender_pair];intros H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End QcM1.

Module QcM2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qo2 QY QT Qh2 QAT QZ Qap QbU Qbu QaF Qx6 Qh3 QaU QpW QQ Qi7 QA1 QVz QjR Qao QJ QN QG QeV Qam QbX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Opaque evaluate guestAst Yi.


Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Definition Yi6E {F}(x z:state 64 F)ev:=
Y7J x z ev/\Yj z ev 168=Yj x ev 168.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.

Lemma Yi6F i:i<280 ->i<>168 ->(ev+n2w 168)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yi6G(x z:state 64 F)args p ls rt rr:
mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->Yi6E x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QAT.YeXf)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YCi en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yj;apply W;apply Yi6F;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi5L ev Fe a 16 Low);lia.
- pose proof(YOG en z tag ex(proj1 M)Body)as Eq.
split;[exact(YQJ x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.

Lemma Yi6H(x z:state 64 F)args p ls rt rr:
mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->Yi6E x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbNC(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YQJ x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi5N ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yj;set(addr:=(ev+n2w 168)%w).
assert(Safe:YeW(Yh guestFn_charge_gas)en addr).
{ apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 M)Ev(YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl).
intros i In;apply Yi6F;cbn in In;intuition lia. }
exact(YgR(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
Lemma Yi6I {F}(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yi6E x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).

destruct(Ypm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdFA;lia|apply YdFA;lia].
- unfold Yj;apply High;try(apply(Yi6F ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcM2.

Module QcM3.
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
Import QbcV QJj Qbty QRD QbcC QbcB Qbc7 QJs QyK QY QT QcLs QcLt QcM0 QcLy QcM1 Qkd Qan Qap Qcb QXU QpW Qyx QQ QeF Qab QA1 Qao QJ Qbw Qag QN QZ QrX QcM2 QG Qad Qae QcLv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).

Definition sender_scan builder(x:S):=rjbL e ev rec x/\Yi62 ev bs pl rows n bo arr tx log msg fence first builder x/\
Yj x ev 168=Yj e ev 168/\Yj x msg 152=Yj e msg 152/\Yi5h e x msg.
Lemma Yi6J builder(x z:S):
sender_scan builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yj z ev 168=Yj x ev 168 ->sender_scan builder z.
Proof.
intros(Ix&L&A&B&Link)Iz C W.
pose proof(Yi64 ev bs pl rows n bo arr tx log msg fence first builder x z
(proj1(proj1(proj1(proj1 Ix)))) (proj1(proj1(proj1(proj1 Iz))))C L)as Post.
refine(conj Iz(conj Post(conj(eq_trans W A)(conj _ _)))).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_&_&_&Top&Fit&_).
change(w2n hp<=scratchStart)in Limit.
- refine(eq_trans _ B);unfold Yj;apply(proj2(proj2(proj2(proj1 C))));left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Init;destruct(proj1 C)as(D&Byte&_&Writes).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
refine(Yi5j x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 L))(proj1(proj1 Post))H D Byte _(Link Init)).
intros q _ U;apply Writes;left;lia.
Qed.

Lemma Yi6K early second p x f args:
reached(creation_cut early second)e p x ->YN p f args ->
exists site,reached(creation_prefix second)e site x/\YN site f args.
Proof.
destruct early;intros At Here.
- exact(YgI YLl _ _ _ _ _ _ _ _(reached_root _ _)At Here).
- exists p;exact(conj At Here).
Qed.

Lemma Yi6L builder second early:
mapped e ->Yb4 e Yc8 Yc7 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_cut early second)e(sender_scan builder).
Proof.
intros M Layout Floor Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as(Ix&Live&A&B0&Link).
refine(conj(Yi6A x z e ev rec hp _ Fe Gap Out Ix)
(conj(Yi65 ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)_)).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Yc0 x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi65 ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi5j x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P
(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yj.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&R&_).
change(w2n ev+280<=2965299200)in R;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc e en second _ M Layout(Ygbd early second e en f args Visit))as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbp x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem Yi6M builder(start:S) (second early:bool):
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->
Yb4 e Yc8 Yc7 YG ->
(second=false ->forall site args,YN site(strlit "get_account")args ->
YcE(creation_prefix second)e(sender_scan builder)site(strlit "get_account")args) ->
YdW(creation_cut early second)e(sender_scan builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yi6L builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=sender_scan builder).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B I;apply(Yi6J builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YQJ x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]).

assert(CheckCut:Yj3(sender_pair second 2)(effect_function(Yi6C second)5)(creation_cut early second)=true)
by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yj3(sender_pair second depth)(effect_function(Yi6C second)5)q=true ->
YdW(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YAa(creation_cut early second)e Q T _(YoW _ _ Q T(Yi6C second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi6K early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi6K early second site x _ _ At Here)as(orig&Ro&Co).
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(Yi6J builder x z(conj Ix Len) (YFm start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi6I start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi5a start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhDW in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi6J builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6H ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi6J builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6G ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6D _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcM3.

Module QcM4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj Qef QY QT QcLu QcLx QcLy QcLz QcM3 Qnk Qan QaJ QZ Qap QXU QpW Qsz QQ Qa8 Qab QVg Qai Qao QJ Qbw Qaa QN QkE QG Qam QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yi6N input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yh guestFn_op_create)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YN site(strlit "get_account")args ->
YcE(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Here x p ls rt r z At(Ix&Live)Enter Body Fl.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(Yi3h input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5g start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
split;[exact Iz|].
destruct(YrZ a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi66 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live&Slot&Msg&Links).
destruct(Yi63 ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic&Tc).
destruct(Yi61 input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(YIF input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(Y4k x c msg eq_refl(Links H))))).
unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Post|].
refine(Ygiz bs tx msg fence first c z ev _(conj(Cells 32 ltac:(lia))_)_ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcM4.

Module QCV.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Definition Yi6O {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjl s ->evaluate(Ygr,s)=(None,t) ->Yg3o QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yal s ->
evaluate(Yal,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell).
End QCV.

Module QcM5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import QcLm QPu QbRK QbY7 QbRJ QbRI QEw QbRH Qsz Qk5 QaI Qav QaJ Qb3 Qb8 QiE Qae ReachKey QXn Qac.
End QcM5.

Module QnI.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.

 
Definition Yi6P(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->
forall bs pl rows n bo arr tx log builder msg fence first,
YlU bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->
Yet(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.

Lemma Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
Yet a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Ix.
pose proof(proj1(proj1 Ix))as(hp&old&fresh&warm&_&_&Lim&Fit&Tx&Fence&Msg&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
exact(conj Floor(conj(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))Ix)).
Qed.
End QnI.

Module Q8U.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ Qsz QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=YgJ op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgJ op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Lemma Y9m input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh(Yh5 op)))e(Yob op)z ->YrD(Yob op)z P) ->
reached QG.entry_call start(Yh(Yh5 op))e ->
reached(YdK(Yh(Yh5 op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YN site f args ->QJ.entry_call x f args p ls rt ->YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(price_route op Op)
e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(Ygc7 op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
destruct(YgBd price_site outside_price(YgJ op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)
_ _ e s _ false(cut_setup op Op)(proj1(price_scan op Op))M(proj1 J)(fun B=>False_ind _(Bool.diff_false_true B))Price eq_refl)
as(z&Rz&Rs&_).
refine(Yi59 input ctxt s0 k lower op z s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig(Cb z Rz)Rs _ Tail Low Here En).
intros l ty Enter.
destruct(YgI Yg6 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgJ op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNe s a _ _ _ l ty Call Enter)).
- destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgJ op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3V]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Ygc7 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-YdR ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QY QaU.
Lemma Yi6Q input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh(Yh5 op)))e(Yob op)z ->YrD(Yob op)z P) ->
reached QG.entry_call start(Yh(Yh5 op))e ->
reached(YdK(Yh(Yh5 op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YN site f args ->QJ.entry_call x f args p ls rt ->Yi3M(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi3R _ bs pl rows n bo arr tx log builder msg fence first
(Y9m input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi6R input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yh5 op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->YrD(Yob op)z P) ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
forall x p ls rt r z,reached(YdK(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL e ev rec z/\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(Yi3O input ctxt s0 k lower a u e e ev rec Yg6 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6Q input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma Yi6S input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yh5 op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->YrD(Yob op)z P) ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi6R input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)).
Qed.

Theorem Yi6T(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yh5 op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->
YrD(Yob op)z P) ->
forall site x args p ls rt,reached(YdK(Yh f0))e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
Yfza rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi57 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi56 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(YgJ op)site)eqn:Mk.
- apply YgBY in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(Y6u x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgT6 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(price_setup_route op Op)
z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi56 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz price_site YfbH price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(Yi58 op _ z mid x(YgJ op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word).
exists key;exact(Y6u x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(YgBX _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr
(YnL x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(YgBW s ev rec Sx)).
Qed.
End Q8U.

Module QcM6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ Qsz QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=YgJ op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgJ op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Lemma Y7j input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yh5 op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
forall z,reached(YdK(Yh f0))e(Yob op)z ->YrD(Yob op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(Yn _ _ _ _ _ _ Rz R)as At.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgJ op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3V]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Ygc7 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(YgI Yg6 _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNe x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in*.
exact(Yi52 input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnL en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yim x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QcM6.

Module Qvh.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbM Qkb Qav Qb3 Qap.
 
Definition Yi6U(start:state 64 HostMemory.HostMemory)lower(code:N->Prop)
(success:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
Y8(dec_clock x) ->code(w2n op) ->
~(exists z,success a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yay a ev rec ->Yad a ev ->
YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Theorem Yi6V input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi6P start lower ->YmD start lower ->
Yi6U start lower(fun v=>v=244 \/v=250) (YgBO).
Proof.
intros D start U P B AWH.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w(w2n op))) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6S input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBT input ctxt s0 k lower a u e e ev rec Yg6(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6T a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
destruct(YgBw start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e f0 Kind Rl Re Fe=>WWcb e f0 Kind Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.

Theorem Yi6W input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi6P start lower ->YmD start lower ->YgBe start lower ->YgBJ start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun H=>False_ind _(NLop H))P2 Arena). }
destruct(classic(exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun _=>Lz)P2 Arena). }
apply(Yg7E start x y u pc Bx Run Ey P2).
exact(Yi6V input ctxt s0 k lower D U P B AWH head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz).
Qed.
End Qvh.

Module QVp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.
Lemma Yi6X op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
YfR mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR mid bs pl rows n bo arr tx log builder msg fence first ->
YdGg mid ev val ->Ydea mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygc9 _ _ _ _(proj1(proj2(YgcH op Op)))Mu R Mark)as(-> & ->).
destruct(Ydem g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnL mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yim mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeb mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YUW mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgcH op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi3S u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi6Y input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(YgJ op)(ev+n2w 240)%w ->
YrD(YeA op)z P ->
reached(YeA op)z(YgcG op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgJ op)]YiM ls rt ->
reached QG.entry_call start YiM(set_locals ls(dec_clock s))) ->
reached(YgcG op)s site x ->lower<=clock x ->
YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
YNp(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcG,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygc9 _ _ _ _(proj1(YgcA 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi3S en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.


pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(YdGh en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YdGa en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(Yi3Q input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
refine(Yi6X op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yim y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YUW y mid ev rv eq_refl Placed)(Ydeb y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Y2S input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(YeA op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YN site f args ->QJ.entry_call x f args p ls rt ->YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgcN op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi6Y input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgI YbX _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgJ op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNe s a _ _ _ l ty Call Enter)).
- destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgJ op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3V]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgcN op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-YdR ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma Yi6Z input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(YeA op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YN site f args ->QJ.entry_call x f args p ls rt ->Yi3M(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi3R _ bs pl rows n bo arr tx log builder msg fence first
(Y2S input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi6a input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
YcE(before_mark YbX(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(Yi3P input ctxt s0 k lower a u e e ev rec YbX _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6Z input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QVp.

Module Qvc.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Definition Yi6b(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
forall bs pl rows n bo arr tx log builder msg fence first,
YlU bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->
Yet(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.


Lemma Yi6c start lower:Yi6b start lower ->Yi6P start lower.
Proof.
intros B head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop.
exact(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Lop))).
Qed.

Definition Yi6d {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start YA s ->evaluate(YA,s)=(None,u) ->lower<=clock u ->
reached YA s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->
Yl e=Yl(Ya0 s(n2w 241)) ->Yay s ev rec ->YH ev ->w2n rec+104<=w2n ev ->
forall site f args,f=strlit "is_account_alive" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjbL e ev rec)site f args.



Theorem paid_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi6b start lower ->YmD start lower ->
bb_ww_callWS start lower ->bb_ww_callGS start lower ->Yi6d start lower ->YgBm start lower ->YgBi start lower.
Proof.
intros D start U P B AWH WS GS Alive Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgBj a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg7E start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgBy start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBT input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>WS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YgBU input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>GS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;exact(Alive a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap site f args Al Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
assert(Op:241=241 \/241=242)by auto.
pose proof(YQM input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
exact(Yi6a input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
End Qvc.

Module QcM7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYd Qax QQ QbRJ Qao QJ Qk5 QN QAh QEw QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Import Qab QU QHR ReachKey QXn QjE Qpa QLf QbRH Qsz Qag Qac Qap Qae Qaa Qaf.

Import QbEz Qbg QadY QEa QEN QbU Qam QaMh QcLn Qxg QbcN QPy Qbu QadW QadX QbX Qbw QEs.
Example paid_warm_check op:(op=241 \/op=242) ->
rrk_check wcall wcx(YfbI op)Yi54(YgJ op)(YKB op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;reflexivity. Qed.


Theorem Yi6e {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
YcE(YKB op)s(fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y65 \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YdFX u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(YdFh en t body r B(proj1 Mu)Run)Dom End);[|exact Live].
intros addr Away;assert(Safe:YeW body en addr).
{ destruct B as[->| ->].
- apply(YdFg en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 Mu)Ev(YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YgR body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
Qed.

Lemma Yi6f {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrD(YKB op)s P ->
forall site args,YN site(strlit "calculate_delegation_cost")args ->
YdGN(YKB op)s P(YgJ op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(YnL x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdGa en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.

Theorem Yi6g {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in

forall site f args,Yi53 f=true ->YN site f args ->YdFV(YKB op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi53 in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;
eapply(Yi6e op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbQ 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YnL x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.

Theorem Yi6h {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in

(forall site args,YN site(strlit "calculate_delegation_cost")args ->
YdGN(YKB op)s P(YgJ op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->
P s ->Ya s(YgJ op)(ev+n2w 240)%w ->
forall mark allow,forallb(YaG mark allow)(functions guestAst)=true ->
rrk_check mark allow(YfbI op)Yi54(YgJ op)(YKB op)=true ->
forall site t,reached(YKB op)s site t ->mark site=true ->P t/\Ya t(YgJ op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi6g op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,YfbI op q=true ->forall x y,reached(YKB op)s q x ->P x ->Ya x(YgJ op)(ev+n2w 240)%w ->
evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold YfbI in L;apply orb_true_iff in L as[L|L].
- pose proof(Ydk _(YbQ 5)q L x y None(YP _ _(proj1 M)_ _ Rq)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
- assert(Orig:q=YdGm(YgJ op))by(destruct q;try discriminate;apply andb_true_iff in L as[_ Eq];now apply bool_decide_spec in Eq).
subst q.
exact(YdGn x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi54 f=true ->YN site' f args ->
YdGN(YKB op)s P(YgJ op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi54 in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YgBV mark allow(YfbI op)Yi54(YgJ op)(YKB op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(YKB op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcM7.

Module QcM8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 QbcN QcM7.
Lemma Yi6i op(mid x:S)val ev:
(op=241 \/op=242) ->mapped mid ->YdGg mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi38 g x val ev M(YUW mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>pose proof(YQ _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygc9 _ _ _ _(proj1(proj2(YgcH op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
Lemma Yi6j op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->
mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrD main start P ->
reached main start(price_and_warm name(paid_tail op))s ->P s ->
reached(price_and_warm name(paid_tail op))s delegated_warm x ->
exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygc9 _ _ _ _(proj1(YgcA 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(YdGh en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
refine(Yi6i op mid x rv ev Op(YQ _ _ _ _ Call Ms)(YUW z mid ev rv eq_refl Placed)_ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Yi6k(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->Yaz op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YrD(YeA op)e P ->
forall site x args p ls rt,reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
Yfza rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgTE op Op)as(Cut&Only&Scan&_).
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YrD(YKB op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Yi6f op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6h op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(YgJ op)site)eqn:Mk.
- apply YgBY in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(Y6u x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgTG op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgcN op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(Yi6j op _ e mid x(YgJ op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word).
exists key;exact(Y6u x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(YgBX _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr
(YnL x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(YgBW s ev rec Sx)).
Qed.

Lemma Yi6l input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
forall site x args p ls rt,reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
exact(Yi6k a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QcM8.

Module QcM9.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import QbU Qax QbRI QPx Qxg Qao Qam.
Import ListNotations.
Open Scope N_scope.

Definition Yi6m(q:prog 64):=negb(sender_site q) &&
match q with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition Yi6n:=Eval vm_compute in grow_bad Yi6m[]20.
Definition Yi6o f:=negb(Ydr Yi6n f) ||bool_decide(f=strlit "ext_code_of") ||
bool_decide(f=strlit "calculate_delegation_cost").
Definition Yi6p:=excludes_site Yi6m Yi6o.
Definition Yi6q(item:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst item=strlit "ext_code_of") ||YaG Yi6m Yi6o item.

Example getter_closed:forallb Yi6q(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example getter_roots op:(op=241 \/op=242) ->Yi6p(YeA op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Lemma Yi6r fs f ps body sh:
forallb Yi6q fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->
Yi6o f=true ->f=strlit "ext_code_of" \/Yi6p body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold Yi6q,YaG in Closed;cbn[fst snd]in Closed;rewrite A in Closed.
apply orb_true_iff in Closed as[Yes|No];[left;now apply bool_decide_spec in Yes|right;exact No].
Qed.
Lemma Yi6s f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->
Yi6o f=true ->f=strlit "ext_code_of" \/Yi6p body=true.
Proof. exact(Yi6r(functions guestAst)f ps body sh getter_closed). Qed.
Local Opaque guestAst Yi Yi6n.
Lemma Yi6t {F} (s:state 64 F)f args b ls rt:
code s=Yi ->entry_call s f args b ls rt ->Yi6o f=true ->f=strlit "ext_code_of" \/Yi6p b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yi6s f ps body sh D A).
Qed.

Section Origin.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition Yi6u(q:prog 64)(u:state 64 F):=exists site x args ls rt,
reached root start site x/\YN site(strlit "ext_code_of")args/\
entry_call x(strlit "ext_code_of")args q ls rt/\u=set_locals ls(dec_clock x).

Lemma Yi6v p(s:state 64 F)q u:code s=Yi ->
reached root start p s ->child_run p s q u ->Yi6p p=true ->
Yi6p q=true \/Yi6u q u.
Proof.
intros C At Step;destruct Step;unfold Yi6p;cbn[excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- assert(A:Yi6o f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto).
destruct(Yi6t _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q as[A _].
destruct(Yi6t _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Lemma Yi6w(x:state 64 F)args q ls rt u b:
code x=Yi ->entry_call x(strlit "ext_code_of")args q ls rt ->
child_run q(set_locals ls(dec_clock x))b u ->Yi6p b=true.
Proof.
intros C(vs&_&L&_)E.
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fc L)as Eq;rewrite Eq in E.
assert(Sh:exists t,Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]t/\Yi6p t=true)by(eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(t&Sh&Safe).
rewrite Sh in E;inversion E;subst;try exact Safe.
match goal with En:entry_call _ _ _ _ _ _|-_=>
destruct(Yi6t _ _ _ _ _ _(C:code(set_locals ls(dec_clock x))=Yi)En ltac:(vm_compute;reflexivity))as[Bad|Ok];[discriminate Bad|exact Ok]end.
Qed.
Theorem Yi6x q u:code start=Yi ->Yi6p root=true ->
reached root start q u ->Yi6m q=true ->Yi6u q u.
Proof.
intros C Safe R Mark.
assert(J:Yi6p q=true \/Yi6u q u).
{ clear Mark;induction R;[now left|].
destruct IHR as[A|(site&x&args&ls&rt&At&Here&Enter& ->)].
- exact(Yi6v _ _ _ _(YP _ _ C _ _ R)R H A).
- left;exact(Yi6w _ _ _ _ _ _ _(YP _ _ C _ _ At)Enter H). }
destruct J as[J|J];[|exact J].
unfold Yi6p in J;destruct q;cbn[excludes_site]in J;rewrite Mark in J;discriminate J.
Qed.
End Origin.
End QcM9.

Module QcMA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN QcM9 QVp QPx Qjl QXy QeI.

Lemma Yi6y(x:S)args p ls rt:
mapped x ->Yi3M x ->
YN(Yh guestFn_ext_code_of)(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&R&I&Addr&Target)
(_& <-) (vs&Av&L&_).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr")]=Some vs)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
match goal with|-Yam ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>
exact(conj(YQ2 x en _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl)
(conj(proj1(YfZ en bs tx key(YdM x en _ _ eq_refl I)
(YCC x en _ _ _ Target eq_refl eq_refl eq_refl)))eq_refl))
end.
Qed.
Lemma Yi6z input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
YN site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(YeA op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:Yi6m site=true).
{ unfold Yi6m;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi6x _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(Yi6y _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6Z input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcMA.

Module QcMB.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx.
End QcMB.

Module Q7W.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Import QcLo QPx Q3s.

Definition Yi70 op:=match paid_tail op with DecCall _ _ _ _ t=>t|_=>panLang.Skip end.
Lemma Yi71 op:(op=241 \/op=242) ->
paid_tail op=Yden(Yi70 op).
Proof. intros[->| ->];reflexivity. Qed.

Example alive_code_path:
route_to Yi3T alive_call YVA(YeA 241)=Some(paid_tail 241) /\
YVA(strlit "ext_code_of")=true.
Proof. split;vm_compute;reflexivity. Qed.
Example sender_code_path op:(op=241 \/op=242) ->
route_to Yi3T sender_site YgTQ(YeA op)=Some(paid_tail op) /\
YgTQ(strlit "ext_code_of")=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Lemma Yi72 input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(YeA op)e site x ->lower<=clock x ->
forallb(YaG mark allow)(functions guestAst)=true ->
route_to Yi3T mark allow(YeA op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->
mark site=true ->mark(paid_tail op)=false ->
exists z,reached(YeA op)e(Yi70 op)z/\reached(Yi70 op)z site x/\
YdR z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No.
destruct(Ygc2 Yi3T mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi71 op Op)in Edge;unfold Yden in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;
pose proof(YaT _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi71 op Op);split;reflexivity).
destruct(YgI YbX _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(YaE _ _ _ _ Rest)as Bound.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi5E input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as(Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>
change(clock x<=clock y)in Bound;
pose proof(Yi3E input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(YNe s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;
apply(Yfo y);[reflexivity|exact Iy]
end.
Qed.

Fixpoint alive_path(q:prog 64):bool:=
if alive_call q then
match q with
|DecCall _ _ f _ t=>YVA f&&excludes_site alive_call YVA t
|_=>false end
else match q with
|Dec _ _ _ t=>alive_path t
|Seq p t=>alive_path p&&excludes_site alive_call YVA t
|If _ p t=>alive_path p&&alive_path t
|panLang.Skip=>true
|_=>false end.
Example paid_alive_path:alive_path(Yi70 241)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi73 {F} p:alive_path p=true ->forall(s x:state 64 F)site,
code s=Yi ->reached p s site x ->alive_call site=true ->Yl x=Yl s.
Proof.
induction p;intros Scan st0 st1 site C At Mk;cbn[alive_path alive_call]in Scan;try discriminate Scan;
try solve[match type of Scan with context[if ?b then _ else _]=>destruct b in Scan;discriminate Scan end];
destruct(Ya2 _ _ _ _ At)as[(_& <-)|(q&u&Edge&Tail)];try reflexivity;
pose proof(Yfb _ _ _ _ C Edge)as Cu;inversion Edge;subst.
- exact(IHp Scan _ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;pose proof(YaT _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
- apply andb_true_iff in Scan;match type of Tail with reached(if ?b then _ else _)_ _ _=>destruct b end;
[exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk)|exact(IHp2(proj2 Scan)_ _ _ Cu Tail Mk)].
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq _ _ alive_closed _ _ _ _ _ _ C E(proj1 Scan))as Safe;
pose proof(YaT _ _ alive_closed _ _ _ _ Cu Safe Tail);congruence end.
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan;pose proof(YaT _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
Qed.
End Q7W.

Module QcMC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN QcM9 QVp QPx Qjl QXy QeI.

Import QcLK Q7W Q3s QVe.
Lemma Yi74 input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
YcE(before_mark YbX(Yh f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yi3w input ctxt s0 k lower a u e e ev rec YbX _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
End QcMC.

Module QcMD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Import QcLo QPx Q3s.

Import Qad QdB Qbj QakG QaG QaK QT3 Q3O QadX Qbu QbX QqH Qbg QEN Q5v Q7W QbdM QbtD Qch Qb1I Qtb Qa1 QbXd QcLJ.

Definition Yi75 op:=before_mark YqW(Yi70 op).
Definition sender_tail op:=match route_to YqW sender_site YgTQ(Yi70 op)with
|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition Yi76 op:=Seq(discard "extend_memory"[Y1E])(sender_tail op).
Definition sender_leaf q:=Ypt q||arithmetic_read_only(arithmetic_reader 12)q.
Definition Yi77 f:=arithmetic_reader 12 f||bool_decide(f=strlit "charge_gas") ||
bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "is_account_alive").

Lemma Yi78 op:op=241 \/op=242 ->
route_to YqW sender_site YgTQ(Yi70 op)=Some(Yi76 op) /\
checked_sequence_spine YqW YhC0(Yi70 op)=true/\
checked_binding_spine sender_site YgTQ(sender_tail op)=true/\
fallthrough_check sender_leaf Yi77(Yi75 op)=true/\
fallthrough_check sender_leaf(fun _=>false)(before_mark sender_site(sender_tail op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Section Contexts.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5F x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi79 main(s t:state 64 F)allow:
YH ev ->mapped s ->P s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->YN site f args ->YdFV main s P site f args) ->
evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Calls Run.
refine(YdFW main s P(Yi5G ev bs pl rows n bo arr tx log builder msg fence first)
sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;exact(Yi5I ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store J E).
- pose proof(Ydk _(YbQ 12)q Read x y None(YP _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);destruct J as(V&Ix).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Yim x y _ _ _ _ _ _ _ _ _ _ _ _ Ix Data D B).
Qed.
End Contexts.
End QcMD.

Module QcME.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Import QcLo QPx Q3s.

Import Qad QdB Qbj QakG QaG QaK QT3 Q3O QadX Qbu QbX QqH Qbg QEN Q5v Q7W QbdM QbtD Qch Qb1I Qtb Qa1 QbXd QcLJ.

Import QcMD Qce Qah QQb.

Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")YmA(YeA op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End QcME.

Module QcMF.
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

Import Qbg QhY Qxg QPx QbtD Qch QQu QJs QyK QY QT Qa3 Qon Qkd Qj8 QcA QZ Qap QbU Qbr Qbu QbM QT3 QD5 Qbq QqH QpW Qyx QQ QjE Qe8 Qbm QeF Qab QbdM Q3O Qao QJ Qbw Qag Qbz Qkw QN Qd8 Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import QbNF.
Import ListNotations.
Definition Yi7A op:=before_mark YqW(YeA op).
Definition Yi7B f:=YgTS f&&negb(bool_decide(f=strlit "extend_memory")).
Lemma Yi7C op:op=241 \/op=242 ->
Yj3 Ypt(effect_function Yi7B 5)(Yi7A op)=true/\
checked_sequence_spine YqW YhC0(YeA op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem Yi7D {F} op(e y o:state 64 F)ev rec r:
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YeA op)e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(Yi7A op,e)=(r,y) ->YaW r ->
rjbL o ev rec y.
Proof.
intros Op M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
pose proof(proj1(Yi7C op Op))as Check.
refine(YAa _ e Q T _(YoW _ _ Q T Yi7B _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
destruct(YgI YqW _ _ _ _ _ _ _ _(reached_root(YeA op)e)At Here)as(q0&R0&Call0).
unfold Yi7B,YgTS in B;repeat rewrite andb_true_iff in B;destruct B as((B&Ng) &Ne).
apply Bool.negb_true_iff in Ne;assert(Nex:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YNc,cc_bnd,Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers q0 f args ltac:(rewrite Wr;reflexivity)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+rewrite Ga in Ng;discriminate Ng.
+exact(Writers q0 f args ltac:(apply orb_true_iff;right;exact Ia)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(Yfz7 _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfys x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma Yi7E {F} op(e x o:state 64 F)ev rec site:
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YeA op)e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->reached(YeA op)e site x ->YqW site=true ->rjbL o ev rec x.
Proof.
intros Op M Fe Gap Wr Ie At Mk.
destruct(YfH _ _ _ _ _(sequence_spine_path YqW YhC0 expansion_closed _
(proj2(Yi7C op Op))e x site(proj1 M)At Mk))as(y&Run&Same).
exact(rjbL_data o y x ev rec(eq_sym Same)(Yi7D op e y o ev rec None Op M Fe Gap Wr Ie Run Logic.I)).
Qed.
End QcMF.

Module QcMG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Import QcLo QPx Q3s.

Import Qad QdB Qbj QakG QaG QaK QT3 Q3O QadX Qbu QbX QqH Qbg QEN Q5v Q7W QbdM QbtD Qch Qb1I Qtb Qa1 QbXd QcLJ.

Import QcMD Qce Qah QQb.

Import Qh2 Qi7 Qx6 QcME QcMF.
Example sender_skip_expansion:excludes_site sender_site YgTQ(discard "extend_memory"[Y1E])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yi7F op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:
code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
reached(YeA op)e(Yi76 op)m ->rjbL o ev rec m ->
Yi5F m ev bs pl rows n bo arr tx log builder msg fence first ->
reached(Yi76 op)m site x ->sender_site site=true ->
YdR x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi76 in Tail,At.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(Yfb _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaT _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Yc1 m u None(strlit "extend_memory")[Y1E]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgI YbX _ _ _ _ _ _(strlit "extend_memory")[Y1E]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNe m q _ _ _ ls rt Hq Enter))as Hit.
destruct(YrP start en C Hit)as(amount&Arg&Small).
destruct(Ypm en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&_&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Py:Yi5F y ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(YE0 ev bs pl rows n bo arr tx log builder msg fence first m y P);try solve[exact D|exact B|exact Low].
- intros k In;apply Keys;cbn in In|-*;tauto.
- apply Keys;cbn;tauto. }
pose proof(Yi5G ev bs pl rows n bo arr tx log builder msg fence first y u Frame Py)as Pu.
destruct(Yi78 op Op)as(_&_&Spine&_&Check).
destruct(YfH _ _ _ _ _(Qb1I.binding_spine_path sender_site YgTQ sender_closed _
Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YQ _ _ _ _ E Mm)as Mu.
destruct(Yi79 ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad)Run)as(_&It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yim t x _ _ _ _ _ _ _ _ _ _ _ _ It(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QQb.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMG.

Module Q7g.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Import QcLo QPx Q3s.

Import Qad QdB Qbj QakG QaG QaK QT3 Q3O QadX Qbu QbX QqH Qbg QEN Q5v Q7W QbdM QbtD Qch Qb1I Qtb Qa1 QbXd QcLJ.

Import QcMD Qce Qah QQb.

Import Qh2 Qi7 Qx6 QcME QcMF QbM QVp QcMG QcMC QcM8 QVe Qd8.
Example cc_no_alive:excludes_site alive_call YVA(YeA 242)=true.
Proof. vm_compute;reflexivity. Qed.
End Q7g.

Module QcMH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Import QcLo QPx Q3s.

Import Qad QdB Qbj QakG QaG QaK QT3 Q3O QadX Qbu QbX QqH Qbg QEN Q5v Q7W QbdM QbtD Qch Qb1I Qtb Qa1 QbXd QcLJ.

Import QcMD Qce Qah QQb.

Import Qh2 Qi7 Qx6 QcME QcMF QbM QVp QcMG QcMC QcM8 QVe Qd8 Q7g QbbK QbbJ Q7r QY QbNb QaF Qyr QO4 Qb9L Qjl QXy.

Definition Yi7G(op:N)(h x:S)ev(bs:word 64)tx:=
exists pm addr,Yj h ev 112=panSem.Word pm/\
(if op=?241 then Yj x pm 32=panSem.Word addr
else Yg0D ev(pm+n2w 32)%w/\Yj h pm 32=panSem.Word addr) /\
(w2n addr+20<=w2n bs \/ (w2n Yz<=w2n addr/\w2n addr+20<=dimword 64) \/Y9z true x tx addr).

Lemma sender_runtime op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
reached(YeA op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
Yi7G op h x ev bs tx ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Cell&Key).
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
change(Yj x pm 32=panSem.Word addr)in Cell;unfold Yj in Cell;rewrite Cell in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
change(Yg0D ev(pm+n2w 32)%w/\Yj h pm 32=panSem.Word addr)in Cell;destruct Cell as(Safe&Old).
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
assert(Phase:account_key_phase true x tx addr).
{ destruct Key as[Low|[High|Heap]].
- exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(YdfM x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Heap. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YQ2 x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(account_key_phase_frame true x en tx addr eq_refl Phase)|].
unfold en.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QcMH.

Module QcMI.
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
Import QaA QaB QkP QbVz QY QT Q1X Qpa QU QDr QYd Q5l QcA QZ Qap QQ QgD QFc QR1 QA1 Q2H Qbn Qacy Qac Qag QwC Qbz Qadj Qbo Qbj QSK QaR QN Qaq Qas QaQ Qc0 QhR QuD Qad Qam Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YYk(s t:S)ev bs tx msg fence first:=
Yln s t ev msg/\YeP s t bs tx msg fence first.
Lemma YHi(s t u:S)ev bs tx msg fence first:
YYk s t ev bs tx msg fence first ->YYk t u ev bs tx msg fence first ->
YYk s u ev bs tx msg fence first.
Proof.
intros(C&R)(D&T);exact(conj(Yp8 s t u ev msg C D)(Yp1 s t u bs tx msg fence first R T)).
Qed.
Lemma pass_frame(s t:S)ev bs tx msg fence first:
Yl t=Yl s ->YYk s t ev bs tx msg fence first.
Proof.
intros E;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal(@memory _ _)E:memory t=memory s).
- intros owns R;exists owns;split;[exact(Yg7 s t _ _ _ _ _ _ E R)|auto].
Qed.
Theorem Yi7H(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YH ev ->YH root ->mapped s ->
let tab:=Yaa(memory s)ev 168 in
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YwZ s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YYk s t ev bs tx msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yx a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybp).
rewrite<-Addr in Tab,Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdGA s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdCp s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YdGC s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop&tgt&Hp&Span&_&_&_&New&Regions).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YB;lia].
apply(proj1(Yfg(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcA s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
split.
- split;[exact(Msg 32 ltac:(lia))|intros addr Big;apply High;change(w2n Yz)with scratchStart;pose proof(proj1 EvFr);lia].
- intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf5c s t bs pl rows n bo arr tx log builder msg fence first O warm_fields
(Build_record_table 152 20 24 4)a hp key value ret RO BsR TxR MsgR(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)
as(_&_&_&_&_&_&_&Post&_).
exists O;split;[exact Post|intros q len I;now left].
Qed.
Theorem Yi7I(s t:S)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
YH child ->YH root ->mapped s ->YfR s child rec root bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->YwZ s(Yaa(memory s)child 168)addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
YYk s t child bs tx msg fence first.
Proof.
intros Fr Root M Live Addr Rel Run.
set(tab:=Yaa(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycf s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybp s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:YfR en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YnL s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Yaa(memory s)child 168=Yaa(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybp).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(YHi s en t child bs tx msg fence first(pass_frame s en child bs tx msg fence first eq_refl)_).
refine(YHi en fin t child bs tx msg fence first _(pass_frame _ _ _ _ _ _ _ _ FrT)).
exact(Yi7H en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M
(YnL s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Rel eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma Yi7J(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s(strlit "code_address")key ->YwZ s(Yaa(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->YYk s t ev bs tx msg fence first.
Proof.
intros M Fr Root P Live Word Key E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6u s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
refine(YHi s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YHi en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
exact(Yi7I en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M
(YnL s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Addr Key Run).
Qed.
Theorem Yi7K(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->YdGg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YSS,s)=(None,t) ->YYk s t ev bs tx msg fence first.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;apply pass_frame;reflexivity.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdGi s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
apply(YHi s mid t ev bs tx msg fence first).
{ destruct(Yc1 s mid None _ _ C)as(pc&ls&rt&rv&z&Enter&Body&Frame&_).
destruct Live as(_&_& (Ev&_) &_&a&b&RM&_).
exact(YBE s mid ev bs pl rows n bo arr tx log builder msg fence first RM
(Y93 s z mid ev(Yi5N ev Fr s z _ _ pc ls rt rv(or_introl eq_refl)M Ev Enter Body)
(YQJ z mid ev(f_equal(@Yy _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)))). }
refine(Yi7J mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YQ _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End QcMI.

Module QcMJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg Qxg QbcN QbcL Qch Qb1I QHR QY QT Qpa QU QZ Qap QbU QAX Qbu QQb QQ QaMh QXn QFc QbEy Qab QcMI QA1 QbEz Qaf QJ Qac Qag Qbo QN QadX QAh Qam QbX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi7L(s t:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->Ylg s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Ya s name(ev+n2w 240)%w ->evaluate(YdGm name,s)=(None,t) ->YYk s t ev bs tx msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdGn s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6u s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(YnL s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
refine(YHi s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YHi en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
refine(Yi7I en z ev rec root bs pl rows n bo arr tx log builder msg fence first _ rv Fr Root M Pen Addr _ Run).
destruct Live as((hp&fp&top& (Hp&_) &_) &_).
exists hp;split;[exact Hp|right].
destruct Fr as(Floor&Roof&_).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi7M(u t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:
mapped u ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
Ylg u ev rec root bs pl rows n bo arr tx log builder msg fence first ->
QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->
YYk u t ev bs tx msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live&Ix&Handles)Enter Run;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y65 \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:YeW body en addr).
{ destruct B as[->| ->].
- apply(YdFg en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 Mu)Ev(YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YgR body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YdFh en t body r B(proj1 Mu)Run)as G.
apply(YBE u t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)).
refine(conj Dom(conj End(conj _ _))).
- intros k In;now rewrite G.
- intros addr Range;apply W;intros i In;apply(Yi5L ev Fr addr i Range);cbn in In;intuition lia.
Qed.

Lemma Yi7N(x y:S)ev bs tx msg fence first:
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
YYk x y ev bs tx msg fence first.
Proof.
intros E D B;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal fst E:memory y=memory x).
- intros owns R;exists owns;split;[|auto].
apply(Yi5K x y bs tx msg fence first owns R D B).
+intros;now rewrite(f_equal snd E:globals y=globals x).
+intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Theorem Yi7O op(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>Ylg x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s(YgJ op)(ev+n2w 240)%w ->evaluate(YgcI op,s)=(None,t) ->YYk s t ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo J Js Word Run.
set(P:=fun x=>J x/\YYk s x ev bs tx msg fence first).
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y E(Jx&H);split;[exact(Yoi x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Jx)|exact(YHi s x y ev bs tx msg fence first H(pass_frame x y ev bs tx msg fence first E))]. }
cut(P t);[intros H;exact(proj2 H)|].
destruct(YgcJ op Op)as(_&Checked&Keeps).
refine(YdGO(YgcI op)s P(YgJ op)(ev+n2w 240)%w Same(YfbI op)YfbJ _ _ _ Checked Keeps s t(reached_root _ _) (conj Js(pass_frame s s ev bs tx msg fence first eq_refl))Word Run).
- intros q Q x y At(Px&W)Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(Ydk _(YbQ 5)q Read x y None(YP _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Yoi x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YHi s x y ev bs tx msg fence first W(Yi7N x y ev bs tx msg fence first Data D B))].
+assert(Orig:q=YdGm(YgJ op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;split;[exact(YfbG x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E)|exact(YHi s x y ev bs tx msg fence first W(Yi7L x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E))].
- intros site f args Q Here x body ls rt rv y At(Px&W)Key Enter E.
unfold YfbJ in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbQ 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Yoi x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YHi s x y ev bs tx msg fence first W(Yi7N x y ev bs tx msg fence first Data D B))].
+apply bool_decide_spec in Charge;split;[|exact(YHi s x y ev bs tx msg fence first W(Yi7M x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_introl Charge)Px Enter E))];eapply YdfD;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;split;[|exact(YHi s x y ev bs tx msg fence first W(Yi7M x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_intror Cost)Px Enter E))];eapply YdfD;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem Yi7P op(s x:S)goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
Ylg s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgJ op)(ev+n2w 240)%w ->
reached(YKB op)s goal x ->price_site goal=true ->YYk s x ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YgcJ op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfH _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(Yi7O op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YHi s t x ev bs tx msg fence first Jt);apply(Yi7N t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QQb.reached_byte_order _ _ _ _ At)].
Qed.
End QcMJ.

Module QcMK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcO Qxg QbcN QbcK QbcM QxQ QT Qpa QU Qkd QYd QEs Qbf QPy Qax QQ4 Qan QZ Qap QAX Qf5 QaM QgL Q8D Qbl Quo QRP QcL8 Qsz QG8 QQ Qa8 Qab Q7W QcLo Qai Q2H Q8j QbEz Q8Z Qao QJ Qac Qag Qaa QN QG QAh Qam Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Definition scratch_below(s:S)(rec:word 64):=
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n sp<=w2n rec.

Lemma Yi7Q(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->scratch_below s rec.
Proof.
intros(_& (fp&sp&_&G&_&H) &_);exists sp;auto.
Qed.
Lemma Yi7R op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
YfR mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR mid bs pl rows n bo arr tx log builder msg fence first ->
YdGg mid ev val ->Ydea mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5A bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygc9 _ _ _ _(proj1(proj2(YgcH op Op)))Mu R Mark)as(-> & ->).
destruct(Ydem g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnL mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yim mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeb mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YUW mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgcH op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
split.
{ apply(Yi7Q u ev rec bs pl rows n bo arr tx log builder msg fence first).
exact(YdGk g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnL mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(YUW mid g _ _ eq_refl Placed)Dl(Project 1)Gate). }
refine(Yi5B u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi7S input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(YgJ op)(ev+n2w 240)%w ->
YrD(YeA op)z P ->
reached(YeA op)z(YgcG op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgJ op)]YiM ls rt ->
reached QG.entry_call start YiM(set_locals ls(dec_clock s))) ->
reached(YgcG op)s site x ->lower<=clock x ->
YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
scratch_below x rec/\Yi5A bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcG,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygc9 _ _ _ _(proj1(YgcA 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
split;[exact(Yi7Q s ev rec bs pl rows n bo arr tx log builder msg fence first Live)|].
exact(Yi5B en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(YdGh en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YdGa en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(Yi3Q input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
refine(Yi7R op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yim y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YUW y mid ev rv eq_refl Placed)(Ydeb y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi7T input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(YeA op)e site x ->lower<=clock x ->
YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5A bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgcN op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi7S input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgI YbX _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgJ op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNe s a _ _ _ l ty Call Enter)).
Qed.
End QcMK.

Module QcML.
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
Import Qjl Qeb QaA QgG Qbg QaB QjA QbXc QkP QbVy QIF QbZz QD6 QbXj QbVz Qar QT Q1X QU Qbf QbHL QbHN QdI Qan Qbh Qaj QMt QgL Quo Qr2 QG8 QQ QbT QcI Qa8 Qaw QsN QnT QR1 Qab Qai QbD QJ Qac Qag Q5k QgB Q0d Qaa Qaj5 QaI QaR QN QG Qaz QaQ Qam QaW Qxe Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import extra.
Theorem Yi7U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YeP s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YR3 s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en _ _ _ _ _ _ RO Before De Be)as Pre.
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
pose proof(YfgJ entry z bs tx msg fence first O
(Yg7 en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz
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
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf5d u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(Yg7 z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YR3 mid t _ _ _ _ _ _ Imid All D B).
Qed.
Theorem Yi7V input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->
forall key,account_key_phase true en tx key ->YeS en bs key ->Ya en(strlit "addr")key ->
YeP en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yqu en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz&ROz&Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi7W input ctxt s0 k ex ef v lower(ev sp:word 64)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->scratchStart<=w2n ev ->
Yln ex ef ev msg/\YeP ex ef bs tx msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run Sp Bound Floor.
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

pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfo ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl
(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yfo z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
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
pose proof(Yfo u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.

pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Hit.
destruct(YfZ en bs tx target Idx(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl))as(Kp&Kb).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
pose proof(eq_trans Ft1(eq_trans Ft2(YjD _ _ _ _ Tail2)):Yl ef=Yl z2)as Final.
split.
- split.
+destruct(YgRn input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Body ltac:(lia)Sponge target Kp Kb eq_refl Rm)as(_&Cell&_).
destruct(YgWQ en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Cell2&_).
exact(eq_trans(proj1(Ygy z2 ef tx msg Final)) (eq_trans Cell2 Cell)).
+intros a H;rewrite(f_equal(@memory _ _)Final:memory ef=memory z2).
rewrite(Yddm en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 a ltac:(change(w2n Yz)with scratchStart;lia)).
exact(Y2W input ctxt s0 k en z v1 a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Rm target Kp eq_refl Sp ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- apply(Yuy ex z2 ef bs tx msg fence first Final).
apply(Yp1 ex en2 z2 bs tx msg fence first).
+apply(Yuy ex z en2 bs tx msg fence first eq_refl).
apply(Yp1 ex en z bs tx msg fence first).
*apply(Yuy ex ex en bs tx msg fence first eq_refl);intros owns R;exists owns;auto.
*exact(Yi7V input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Rm Sponge target Kp Kb eq_refl).
+exact(Yi7U en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2).
Qed.
End QcML.

Module QcMM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qbg Qxg QPx Qch Qb1I QxQ QT Qkd Qax Qh2 QEN Qap QaK Qf5 Qtb Qx6 Qbl QQb Qbx QpW Qsz QQ Qi7 Qab QA1 QcMG QcMD Q5v Qaf QJ Qac Qag Qbo QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Section Tail.
Context(o:S)(ev:word 64).
Local Abbreviation P:=(fun x:S=>FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Y7J o x ev).
Lemma Yi7X(s t:S):Yl t=Yl s ->P s ->P t.
Proof.
intros E(V&W);split;[rewrite(f_equal(@globals _ _)E:globals t=globals s);exact V|].
exact(Y93 o s t ev W(YQJ s t ev(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
Qed.

Lemma Yi7Y main(s t:S):
YH ev ->mapped s ->P s ->fallthrough_check sender_leaf(fun _=>false)main=true ->
evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Run.
refine(YdFW main s P Yi7X sender_leaf(fun _=>false)
_ ltac:(intros ? ? ? Bad;discriminate Bad)main Check s t(reached_root _ _)I Run).
intros q Pass x y R(V&J)E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;split;[rewrite(proj2(Ybj _ _ _ _ E));exact V|].
exact(Y93 o x y ev J(Yi5M ev Fe x y _ _ Store V E)).
- pose proof(Ydk _(YbQ 12)q Read x y None(YP _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Y93 o x y ev J(YQJ x y ev Data D B)).
Qed.
End Tail.
Theorem Yi7Z op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:
code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
reached(YeA op)e(Yi76 op)m ->rjbL o ev rec m ->
Yi5F m ev bs pl rows n bo arr tx log builder msg fence first ->
reached(Yi76 op)m site x ->sender_site site=true ->
Y7J m x ev.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi76 in Tail,At.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(Yfb _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaT _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Yc1 m u None(strlit "extend_memory")[Y1E]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgI YbX _ _ _ _ _ _(strlit "extend_memory")[Y1E]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNe m q _ _ _ ls rt Hq Enter))as Hit.
destruct(YrP start en C Hit)as(amount&Arg&Small).
destruct(Ypm en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Y:Y7J m y ev).
{ refine(conj D(conj B(conj _ _))).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdFA;lia|apply YdFA;lia]. }
assert(V:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact(proj1 P)).
pose proof(Yi7X m ev y u Frame(conj V Y))as Pu.
destruct(Yi78 op Op)as(_&_&Spine&_&Check).
destruct(YfH _ _ _ _ _(Qb1I.binding_spine_path sender_site YgTQ sender_closed _
Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YQ _ _ _ _ E Mm)as Mu.
destruct(Yi7Y m ev _ u t Fe Mu Pu Check Run)as(_&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Y93 m t x ev W);apply(YQJ t x ev(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QQb.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMM.

Module QcMN.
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
Import Qjl QaA Qbg QkP QbXd QbVz Qar QT Q1X QU QbHM Qan QbEX Qaj QgL QOd QQ QbT Qa8 QsN QnT Q47 QVn Qab QA1 Qai QJ Qaa QMI QaI QaR QMy QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yi7a input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YGj(Yh guestFn_get_account_optional)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf5w en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.

Lemma Yi7b input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->
forall key,account_key_phase true en tx key ->YeS en bs key ->Ya en(strlit "addr")key ->
YeP en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yqu en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(Yf5t(Yh guestFn_get_account_optional)en en z key ret
bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M At)
(reached_root _ _)RM RO BsR TxR MsgR Kp Kb Ka
(Yi7a input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O D At U P Run Low Sponge P88)Run)
as(_&ROz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.

Theorem Yi7c input ctxt initial k en t ret lower(ev sp:word 64)bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,Yaj bs tx ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->
Ya en(strlit "addr")key ->YdR en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n ev ->w2n sp<=w2n ev ->
YdR t bs pl rows n bo arr tx log builder msg fence first/\
Yln en t ev msg/\YeP en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM Sp Floor Bound.
destruct(YfZ en bs tx key(proj2(proj2 RM))(or_introl(conj Hi Fit)))as(Kp&Kb).
pose proof(YgRo input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Addr(proj1 RM))as(_&Cell&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R&Cache&I).
pose proof(YfgQ input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(Yim y);assumption|].
pose proof(Qaa.Yn _ _ _ _ _ _ Visit At)as Hit.
destruct(YfZ x bs tx key I(or_introl(conj Hi Fit)))as(Kx&Bx).
split.
- split;[exact Cell|].
intros a A;change(memory last a=memory en a).
rewrite(f_equal fst Data:memory last=memory u).
exact(Yfa1 input ctxt initial k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
Hit R Kx eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)).
- apply(Yp1 en y _ bs tx msg fence first).
+apply(Yp1 en x y bs tx msg fence first).
*exact(proj2(YBE en x ev bs pl rows n bo arr tx log builder msg fence first(proj1 RM)
(YQJ en x ev eq_refl eq_refl eq_refl))).
*exact(Yi7b input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P B ltac:(lia)R Sponge key Kx Bx eq_refl).
+intros owns R0;exists owns;split;[|auto].
lazymatch goal with|-Y7 ?fin _ _ _ _ _ _=>apply(Yi5K y fin bs tx msg fence first owns R0 Dom Byte)end.
*intros k0 _;change(FLOOKUP(globals last)k0=FLOOKUP(globals y)k0);rewrite(f_equal snd Data:globals last=globals u);reflexivity.
*intros a _;exact(f_equal(fun d=>fst d a)Data).
Qed.
End QcMN.

Module QcMO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLJ Qbg QkP Q3s Qxg QbVz QbtD Qch Qar QxQ QT Qah Qpa Qkd Qax QEN Qce Qan QaJ QZ Qap Qf5 QgL QQb Quo Qsz QQ Qa8 Qab QcMN QcMK Q7W QbdM QA1 QcME QcMD Q5v Q7g Qai Qaf Qao QJ Qac Qag Qaa QN QG Qam Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")YmA(YeA op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Definition Yi7d(x:S):=
Yi5F x ev bs pl rows n bo arr tx log builder msg fence first/\
Yln o x ev msg/\YeP o x bs tx msg fence first.

Lemma Yi7e(x y:S):Yi7d x ->
Yi5F y ev bs pl rows n bo arr tx log builder msg fence first ->
Yln x y ev msg ->YeP x y bs tx msg fence first ->Yi7d y.
Proof.
intros(_&C&R)I C' R';exact(conj I(conj(Yp8 o x y ev msg C C')(Yp1 o x y bs tx msg fence first R R'))).
Qed.

Lemma Yi7f(x y:S):Yi7d x ->
Yi5F y ev bs pl rows n bo arr tx log builder msg fence first ->
Y7J x y ev ->Yi7d y.
Proof.
intros J Y W;destruct(YBE x y ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(proj1 J)))W)as(C&R).
exact(Yi7e x y J Y C R).
Qed.

Lemma Yi7g(x y:S):Yi7d x ->Yy y=Yy x ->
memaddrs y=memaddrs x ->be y=be x ->Yi7d y.
Proof.
intros J E D B;apply(Yi7f x y J);[|exact(YQJ x y ev E D B)].
destruct(proj1 J)as(V&I);split;[rewrite(f_equal snd E:globals y=globals x);exact V|].
exact(Yim x y _ _ _ _ _ _ _ _ _ _ _ _ I E D B).
Qed.
Lemma Yi7h(x y:S):Yl y=Yl x ->Yi7d x ->Yi7d y.
Proof.
intros E J;exact(Yi7g x y J(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)).
Qed.
Lemma Yi7i main(s t:S)allow:
YH ev ->mapped s ->Yi7d s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->YN site f args ->YdFV main s Yi7d site f args) ->
evaluate(main,s)=(None,t) ->Yi7d t.
Proof.
intros Fe M I Check Calls Run.
refine(YdFW main s Yi7d Yi7h sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;apply(Yi7f x y J).
+exact(Yi5I ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store(proj1 J)E).
+exact(Yi5M ev Fe x y _ _ Store(proj1(proj1 J))E).
- pose proof(Ydk _(YbQ 12)q Read x y None(YP _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yi7g x y J Data D B).
Qed.

Lemma Yi7j x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
YH ev ->mapped x ->Yi7d x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Yi7d y.
Proof.
intros K Fe M I Enter Run;apply(Yi7f x y I).
- exact(Yi5J ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M(proj1 I)Enter Run).
- exact(Yi5N ev Fe x y f args p ls rt rv K M(proj1(proj1 I))Enter Run).
Qed.
End Transit.

Theorem Yi7k input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
YfR e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
reached(YeA op)e(Yi70 op)z ->
YdR z bs pl rows n bo arr tx log builder msg fence first ->
scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi70 op)z(Yi76 op)m ->
Yi7d z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))). }
destruct(Yi78 op Op)as(_&Spine&_&Check&_).
destruct(YfH _ _ _ _ _(QbtD.sequence_spine_path YqW YhC0 expansion_closed _
Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi7d z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]]. }
assert(T:Yi7d z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi7i z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(YgI YqW _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi77 in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(YbQ 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi7g z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi7j z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi7j z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YV1 op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(YrZ a u e x y YbX _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yl x=Yl z).
{ destruct Op as[->| ->].
- destruct(YgI YqW _ _ _ _ _ _ _ _(reached_root(Yi70 241)z)R Here)as(w&Q&H).
apply(Yi73 _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YN]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaT _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No. }
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp. }
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi7c input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr
(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi7e z ev bs pl rows n bo arr tx log builder msg fence first en y
(Yi7h z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y5r en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy]. }
apply(Yi7g z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QQb.reached_byte_order _ _ _ _ Rm).
Qed.
End QcMO.

Module QcMP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QbVy Q3s Qxg QbcN QbVz QbcK QPx QxQ Qb8 QT Qpa Qkd QPy Qax Qb3 QQ4 Qan QaJ Qap QAX Qf5 QbM QaM QgL Q8D Qbl QVe Quo Qrk QRP QpW Qsz QQ QbT Qa8 QR1 Qab QcMC QcMK Q7W QcMF QbdM QcML QVp QcM8 QA1 QcMM QcMG QcMD Q7g QcMO Qai Qaf Qao QJ Qac Qag Qaa QN QG Qd8 Qam QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yi7l input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(YeA op)e site x ->lower<=clock x ->
forallb(YaG mark allow)(functions guestAst)=true ->
route_to Yi3T mark allow(YeA op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->
mark site=true ->mark(paid_tail op)=false ->w2n rec<=w2n ev ->
exists z,reached(YeA op)e(Yi70 op)z/\reached(Yi70 op)z site x/\
scratch_below z rec/\YdR z bs pl rows n bo arr tx log builder msg fence first/\
exists prior,reached(YeA op)e(paid_tail op)prior/\lower<=clock prior/\
YdR prior bs pl rows n bo arr tx log builder msg fence first/\
Yln prior z ev msg/\YeP prior z bs tx msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No Gap.
destruct(Ygc2 Yi3T mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi71 op Op)in Edge;unfold Yden in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;
pose proof(YaT _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi71 op Op);split;reflexivity).
destruct(YgI YbX _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(YaE _ _ _ _ Rest)as Bound.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi7T input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as((sp&Sp&BoundSp) &Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>
change(clock x<=clock y)in Bound;
pose proof(Yi3E input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(YNe s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;
split;[exists sp;split;[exact(Yde1(set_locals ls(dec_clock s))y sp rv Ms Sp B)|exact BoundSp]|];
split;[apply(Yfo y);[reflexivity|exact Iy]|];
exists s;split;[exact Price|split;[lia|split;[exact(Yfo(set_locals ls(dec_clock s))s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)|]]];
pose proof Fr as(FloorEv&_);
destruct(Yi7W input ctxt s0 k _ y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(YNe s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B Sp ltac:(lia)FloorEv)as(Cells&Reg);
split;[exact Cells|];
lazymatch goal with|-YeP _ ?fin _ _ _ _ _=>
apply(Yuy s y fin bs tx msg fence first eq_refl)
end;
intros owns Rt;exact(Reg owns(Yg7 s(set_locals ls(dec_clock s))_ _ _ _ _ _ eq_refl Rt))
end.
Qed.
Lemma Yi7m input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Yad a ev ->reached(YeA op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\
exists z,reached(YeA op)e(paid_tail op)z/\lower<=clock z/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yln z x ev msg/\YeP z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgTQ
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk
ltac:(rewrite(Yi71 op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(Ygc2 YqW sender_site YgTQ sender_closed _ _(proj1(Yi78 op Op))
z x site(YP _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yi7k input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(Yn _ _ _ _ _ _ Rz Rm)as Am.

assert(Bank:rjbL e ev rec m).
{
refine(Yi7E op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yy _)En:Yy e=Yy a)as E.
split;[exact(conj(Yer a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yen a e ev E Pb)|exact(proj1(proj1 J))]. }
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBT input ctxt s0 k lower a u e e ev rec YbX _ q av D U Saved Site Rd DRun Low Fe Gap Call
(fun y b ls rt R Enter=>Yi6l input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)). }
apply orb_true_iff in W as[W|Al].
- exact(Yi6a input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(Yi74 input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av
D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaT _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi7F op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi7Z op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YBE m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(Yp8 prior z x ev msg Cp(Yp8 z m x ev msg C1 C2))
(Yp1 prior z x bs tx msg fence first Reg(Yp1 z m x bs tx msg fence first R1 R2))).
Qed.
End QcMP.

Module QcMQ.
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
Import Qado Qbg QaB QY Qpa QU QEs Qbf QZ Qap Qadm QQ Qaw QwZ Qab QcMI QA1 QJ Qac Qag Qad QeJ Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Theorem Yi7n(s t:St)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,Yo s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yo u stop/\
YYk s u ev bs tx msg fence first/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp&fp&top& (Ptr&_) &Ord) &_).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaD(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Fresh:P u).
{ apply(YdGR s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,Yab;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }

exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|]]]].
split.
- assert(Old:forall q,w2n q+8<=w2n hp ->memory u q=memory s q).
{ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem). }
split.
+split.
*destruct Live as(_&_&_&_&a&b& (h&_&_&_&H&_&_&_&_&_&Msg&Fit&_) &_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|right].
change(w2n stop<=scratchStart)in Limit;pose proof(proj1 Ev);lia.
+intros owns R;exists owns;split;[|auto].
apply(Yti s u bs tx msg fence first owns hp stop R).
constructor;[exact Ptr|exact S|unfold stop,Yab;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]].
Qed.
Theorem Yi7o(s t:St)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\YYk s z ev bs tx msg fence first) ->YYk s t ev bs tx msg fence first.
Proof.
intros M Ev Root P Live Run Code.
set(Q:=fun x=>P x/\YYk s x ev bs tx msg fence first).
assert(Same:forall x y:St,Yl y=Yl x ->Q x ->Q y).
{ intros x y E(Px&W);split;[|exact(YHi s x y ev bs tx msg fence first W(pass_frame x y ev bs tx msg fence first E))];apply(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]. }
assert(Read:forall p x y r,mapped x ->Q x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->Q y).
{ intros p x y r Mx(Px&W)Check E. pose proof(Ydk _(YbQ 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px)|].
destruct Px as(_&_&_&_&a&b&R&_).
exact(YHi s x y ev bs tx msg fence first W(YBE x y ev bs pl rows n bo arr tx log builder msg fence first R(YQJ x y ev G D B))). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao4 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:Q z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
cut(Q t);[intros H;exact(proj2 H)|].
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGW,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbQ 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
destruct(Same z mid eq_refl Pz)as(Pmid&Wmid).
assert(Py:Q y).
{ split;[exact(YnL mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B Pmid)|].
destruct Pmid as(_&_&_&_&a&b0&R&_).
exact(YHi s mid y ev bs tx msg fence first Wmid(YBE mid y ev bs pl rows n bo arr tx log builder msg fence first R(YQJ mid y ev Ec D B))). }
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Pg:Q gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YRx YdGX,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YRx,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YRx gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YRx gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YQ _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(Yi7n after fin(strlit "da")YdGZ YdGY ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root(proj1 Pa)Decision)
as(hp&stop&u&out&_&_&_&_&Wu&Pu&R&RunQ&Eq).
apply(Same out fin Eq);exact(Read YdGY u out _(path_mapped _ _ _ _ Ma R) (conj Pu(YHi s after u ev bs tx msg fence first(proj2 Pa)Wu)) (proj2(proj2 delegation_readers))RunQ).
Qed.
End QcMQ.

Module QcMR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QbcO Qxg QbcN QbVz QbcK QbcM QPx QxQ Qb8 QT Qpa QU Qkd QYd QEs Qbf QPy Qax Qb3 Qan QaJ QZ Qap QAX Qf5 QbM QaM QgL Qbl Qrk QRP QcL8 Qsz QG8 QQ QbT Qa8 Qab QcMP QcMK Q7W QcLo QcML QcMI QcMQ Qai Q2H Q8j QbEz Qao QJ Qac Qag Qaa QN QG QAh Qam QPu QiE Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yi7p op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
YfR mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR mid bs pl rows n bo arr tx log builder msg fence first ->
YdGg mid ev val ->Ydea mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->
YYk mid x ev bs tx msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygc9 _ _ _ _(proj1(proj2(YgcH op Op)))Mu R Mark)as(-> & ->).
apply(YHi mid g u ev bs tx msg fence first(pass_frame mid g ev bs tx msg fence first eq_refl)).
exact(Yi7K g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnL mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(YUW mid g _ _ eq_refl Placed)Dl(Project 1)Gate).
Qed.

Lemma Yi7q input ctxt s0 k lower(en y:S)ev rec bs pl rows n bo arr tx log builder msg fence first orig rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YiM en ->lower<=clock y ->mapped en ->YH ev ->w2n rec<=w2n ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P en ->YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")orig ->Yd5 en bs tx orig ->
evaluate(YiM,en)=(Some(panSem.Return rv),y) ->
(forall b ls rt val z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->P z) ->
YYk en y ev bs tx msg fence first.
Proof.
intros D start U Saved Root Low M Fr Gap Floor Order P Live Ix A Key Call Inner.
refine(Yi7o en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv M Fr Fr Live Call _).
intros b ls rt val z Enter Run;split;[exact(Inner b ls rt val z Enter Run)|].
pose proof Enter as(vs&_&Found&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fc Found)as ->.
set(v:=set_locals ls(dec_clock en))in*.
assert(Path:reached YiM en(Yh guestFn_ext_code_of)v).
{ eapply reached_child;[apply reached_root|unfold YiM;econstructor;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ Path Call Run)as Time.
destruct(Yi5B en bs pl rows n bo arr tx log builder msg fence first _ orig _ ls rt M Floor Order Ix A Key Enter)as(Rt&target&Addr&Loc).
destruct(Yi7Q en ev rec bs pl rows n bo arr tx log builder msg fence first Live)as(sp&Sp&Bound).
exact(YHi en v z ev bs tx msg fence first(pass_frame en v ev bs tx msg fence first eq_refl)
(Yi7W input ctxt s0 k v z val lower ev sp bs pl rows n bo arr tx log builder msg fence first target D
(Yn _ _ _ _ _ _ Root Path)U Saved ltac:(lia)Floor Rt Order Addr Loc Run Sp ltac:(lia) (proj1 Fr))).
Qed.
Lemma Yi7r input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(YgJ op)(ev+n2w 240)%w ->
YrD(YeA op)z P ->
reached(YeA op)z(YgcG op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgJ op)]YiM ls rt ->
reached QG.entry_call start YiM(set_locals ls(dec_clock s))) ->
reached(YgcG op)s site x ->lower<=clock x ->
YN site(strlit "ext_code_of")[Var Local(strlit "code_address")] ->w2n rec<=w2n ev ->
YYk s x ev bs tx msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Gap.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcG,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygc9 _ _ _ _(proj1(YgcA 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_&Bad);discriminate Bad.
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(YdGh en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YdGa en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(Yi3Q input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
pose proof(Yi7q input ctxt s0 k lower en y ev rec bs pl rows n bo arr tx log builder msg fence first orig rv D U Saved
(Real _ _ Enter)ltac:(lia)Ms Fr Gap Floor Order(Same s en eq_refl Live)Ien Aen(or_introl Range)Call Inner)as Pass;
refine(YHi s en x ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)
(YHi en y x ev bs tx msg fence first Pass(YHi y mid x ev bs tx msg fence first
(pass_frame y mid ev bs tx msg fence first eq_refl)_)));
refine(Yi7p op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site[Var Local(strlit "code_address")]
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yim y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YUW y mid ev rv eq_refl Placed)(Ydeb y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma Yi7s input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Yad a ev ->reached(YeA op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\
exists z,reached(YeA op)e(YgcG op)z/\lower<=clock z/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yln z x ev msg/\YeP z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

destruct(Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi71 op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi71 op Op);reflexivity).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(YgcN op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(YaE _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YHi s mid x ev bs tx msg fence first _ Pass).
refine(Yi7r input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _
D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgI YbX _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgJ op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(Yn _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YNe s q _ _ _ l ty H Enter))).
Qed.
End QcMR.

Module Q7X.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhY QbcO Qxg QbcL QPx QbRK Qb8 QT Qpa QU QPy Qax Qb3 QaJ Qap QAX QaF Qf5 QbM QgL Qbl Qrk QQ QQZ Qfv QbRJ QcMI QcMJ QA1 QcMR Qai QbEz Qqn Qao QJ Qac Qag Qaa QN QG QeV QAh Qam QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yi7t(s t:S)key f args ev cost:
YrE f=Some cost ->mapped s ->YH ev ->YF s ev ->
YxA s t key f args ->Y7J s t ev.
Proof.
intros Price M Fr Ev Bind.
destruct Bind as(vs&p&ls&sh&val&z&Args&Look&Run& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).

assert(Frame:globals z=globals s/\forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory z a=memory s a).
{ unfold YrE in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YCi en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp val Ev Read Run)as(Gl&_&Mem).
split;[exact Gl|intros a A;apply Mem;exact(Yi5L ev Fr a 16 A ltac:(lia))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwW en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
split;[exact Gl|intros a A;apply Mem;destruct A;[left;lia|right;lia]]. }
destruct Frame as(G&Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
refine(conj Dom(conj End(conj _ Keep))).
intros k In;change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);now rewrite G.
Qed.

Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
 
Lemma Yi7u ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
forall p cut(s u:S)q bound,
nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->
Ylg s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->
exists z,reached p s cut z/\reached cut z q u/\mapped z/\
Ylg z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\
YYk s z ev bs tx msg fence first/\
(scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
split;[apply pass_frame;reflexivity|cbn[scanned_to];exact Prev].
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(YrE _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaT m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
assert(Bind:YxA s(set_var k val(set_locals(locals s)z0))k f args)
by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);
pose proof(YQ _ _ _ _ B M)as Mu;
pose proof(YgBc s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;
pose proof(YZz s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;
pose proof(proj1 Ps)as(_&_&Stack&_);
pose proof(YdFe key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;
destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdFd key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z&Path&Last&Mz&Pz&PassZ&Kz);
exists z;split;[exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];
split;[|cbn[scanned_to];rewrite Price;exact Kz];
exact(YHi s(set_var k val(set_locals(locals s)z0))z ev bs tx msg fence first
(YBE s _ ev bs pl rows n0 bo arr tx log builder msg fence first(proj1(proj1(proj2 Ps)))
(Yi7t s _ k f args ev cost Price M Fe(proj1 Stack)Bind))PassZ)
end end.
Qed.
End PriceReach.
Theorem Yi7v op(e x:S)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YH ev ->
let J:=fun u=>Ylg u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(YeA op)e goal x ->price_site goal=true ->
YYk e x ev bs tx msg fence first.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YgTE op Op)as(Cut&_&Sc&_).
destruct(YgcM op Op)as(Scan&Check).
destruct(Yi7u price_site outside_price(YgJ op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)
_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z&Rz&Rs&Mz&Pz&PassZ&Kz).
apply(YHi e z x ev bs tx msg fence first PassZ).
exact(Yi7P op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz(Kz Sc)Rs Mk).
Qed.

Lemma Yi7w input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Yad a ev ->reached(YeA op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\
YYk a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

destruct(Yi7s input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YHi a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YHi e mid x ev bs tx msg fence first
(Yi7v op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End Q7X.

Module QtU.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz Qef QY Qgr Q7X QcMI QkP.

Import Qkz.
 
Definition Yi7x(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
YoK(dec_clock x).

Lemma Yi7y start lower:Yi7x start lower ->Yi6b start lower.
Proof.
intros Core head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op
bs pl rows n bo arr tx log builder msg fence first
(ev&rec&r&t&Fr&Lo&Gap&Stack&RM&Rows&Links).
exact(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first RM
(Core head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op)).
Qed.

 
Lemma Yi7z(s:state 64 HostMemory.HostMemory)ev rec msg bs pl rows n bo arr tx log builder other fence first:
YlU bs pl rows n bo arr tx log builder other fence first s ->
Yay s ev rec ->Ybg s ev msg ->
YbT s msg 152/\YbT s msg 160.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&_& (hp&Rows) &_)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
exact(YCf s hp ev a b msg Rows L).
Qed.

Definition Yi80(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
Yam a bs pl rows n bo arr tx log builder msg fence first/\
Ybg a ev msg/\YcB bs tx msg fence first x ev.

Import Qvh.
Theorem Yi81 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi7x start lower ->YmD start lower ->
Yi80 start lower ->
Yi6U start lower(fun v=>v=242) (fun a z _=>YgBf a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
(or_intror E242)ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7z a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgBx start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YQM input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBT input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3h input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHi x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);
exact(YKf 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6a input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.

Theorem Yi82 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi7x start lower ->YmD start lower ->
Yi80 start lower ->YgBi start lower ->YgBe start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,YgBf a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg7E start x y u pc Bx Run Ey P2).
exact(Yi81 input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz).
Qed.

Theorem Yi83 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi7x start lower ->YmD start lower ->
Yi80 start lower ->
Yi6U start lower(fun v=>v=241) (fun a z _=>YgBj a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
(or_introl E241)ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7z a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgBy start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YQM input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBT input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3h input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHi x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);
exact(YKf 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi74 input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6a input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.

Theorem selected_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi7x start lower ->YmD start lower ->
Yi80 start lower ->YgBm start lower ->YgBi start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgBj a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg7E start x y u pc Bx Run Ey P2).
exact(Yi83 input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz).
Qed.
End QtU.

Module QcMS.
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
Import ffi.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import option.
Import ZArith.
Import Classical.

Import ListNotations.
Import QbJ Qo2 QT Qax Qap QbU QFs Qbr QbNG QCd QXU QpW Qyx QQ QjE Qaw Qab Qao QJ Qbw QN QbRI Qae.
Open Scope N_scope.
Definition creation_setup f:=Ydr YhW f||bool_decide(f=strlit "get_account").
Definition Yi84(q:prog 64):=match q with
|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f&&negb(bool_decide(f=strlit "extend_memory")) &&negb(bool_decide(f=strlit "get_account"))
|_=>false end.
Definition Yi85:=Eval vm_compute in grow_bad Yi84[]20.




Definition creation_prefix(double:bool):=before_mark Yjh(Yh(if double then guestFn_op_create2 else guestFn_op_create)).


Local Opaque Yi guestAst evaluate Yi85.
End QcMS.

Module QtX.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz Qef QY Qgr Q7X QcMI QkP.

Import Qkz.
 

Import QtU QcMS Qke QbEU QbEW QXU Qb3 Qkb Qsu QQ.
Definition Yff(d:bool):=Yh(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers(d:bool) {F}(e:state 64 F)ev rec:=
(d=false ->forall site args,YN site(strlit "get_account")args ->
YcE(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\
(forall site f args,(if d then YfZu f else YfZk f)=true ->f<>strlit "alloc" ->YN site f args ->
YcE(creation_prefix d)e(rjbL e ev rec)site f args) /\
(forall en,reached(Yff d)e YbB en ->YfzS e ev rec en) /\
(forall u2 last2 exn,reached(Yff d)e YcR u2 ->qbb e ev rec u2 ->
evaluate(YcR,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End QtX.

Module QcMT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJj QVs Qb1I Qke Qax QbU Qbr Qck Qbm Qao QJ Qac QN QtX QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Definition Yi86(q:prog 64):=match q with
|Seq(If _(Raise _ _)panLang.Skip) (Dec k _ _ _) =>bool_decide(k=strlit "call_data")
|_=>false end.
Definition Yi87 f:=bool_decide(f=strlit "generic_create").
Definition Yi88(q:prog 64):=match q with
|DecCall _ _ f _ _|panLang.Call _ f _=>Yi87 f
|_=>false end.
Definition Yi89:=Eval vm_compute in grow_bad Yi88[]20.
Definition Yi8A f:=negb(Ydr Yi89 f).

Example generic_origin_tables:
forallb(YqF Yi86 Yi87)(functions guestAst)=true/\
forallb(YaG(YhU Yi86(fun _=>false))(fun _=>true))(functions guestAst)=true/\
forallb(YaG Yi88 Yi8A)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example generic_op_shape d:
excludes_site(YhU Yi86(fun _=>false))(fun _=>true)(Yff d)=true/\
Yi86(Yff d)=false/\
checked_binding_spine Yi88 Yi8A(Yff d)=true/\
before_mark Yi88(Yff d)=QJj.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.

Lemma YXl d(e en:S):
code e=Yi ->reached(Yff d)e YbB en ->
exists pre,evaluate(QJj.creation_prefix d,e)=(None,pre) /\Yl en=Yl pre.
Proof.
intros C R.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Yf8 Yi86(fun _=>false)Yi87 D Par
(Yff d)e en YbB C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi88 q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi88 Yi8A Closed _ Spine e x q C At Mark)as Path.
destruct(YAx _ _ _ _ _ Path)as(pre&Run&Frame).
rewrite Cut in Run;exists pre;split;[exact Run|exact(eq_sym Frame)].
Qed.
End QcMT.

Module QcMU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJj QVs Qb1I Qke Qax QbU Qbr Qck Qbm Qao QJ Qac QN QtX QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.


Import QcMT QZ1 QXU QaN Qb0t Qbc8 Qbc9 Qbc7 QU Qad Qae Qab QQ.
Import ListNotations.

Lemma Yi8B target(u:S)p s:
caller_path Yi88 target u p s ->Yjh target=true ->
caller_path Yjh target u p s.
Proof.
intros P On.
assert(Off:forall q,Yi88 q=false ->Yjh q=false)by(intros q;destruct q;cbn;auto).
induction P as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- apply at_mark;exact On.
- eapply after_dec;[exact(Off _ Mk)|exact Ev|exact Sh|exact IH].
- eapply after_seq;[exact(Off _ Mk)|exact Ev|exact IH].
- eapply after_bind;first[exact(Off _ Mk)|eassumption|reflexivity].
Qed.

Lemma Yi8C d(e en:S):
mapped e ->reached(Yff d)e YbB en ->
exists u prior ca,caller_path Yjh(YCs d)u(creation_body d)e/\
evaluate(creation_cut true d,e)=(None,prior) /\Yo prior ca/\
(w2n ca<=w2n Yz ->w2n ca+24<=w2n(Yab ca(n2w 24))) /\
Ya en(strlit "contract_address")ca.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Yf8 Yi86(fun _=>false)Yi87 D Par
(Yff d)e en YbB C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi88 q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi88 Yi8A Closed _ Spine e x q C At Mark)as Path.

assert(First:first_mark Yi88(Yff d)=Some(YCs d))by(destruct d;vm_compute;reflexivity).
pose proof(Yegz _ _ _ _ _ Path)as Fst;rewrite First in Fst;injection Fst as<-.
destruct Here as[Ef Ea];subst f args.
pose proof(Yi8B _ _ _ _ Path eq_refl)as P.
destruct(Ygbi e x d M P)as(y&z&ca&To&Hp&_&_&Room&Limit&_&LocalKey&_).
destruct(YAx _ _ _ _ _ To)as(prior&E&Frame).
rewrite Ygbj in E.
exists x,prior,ca;refine(conj P(conj E(conj _(conj Room _)))).
- unfold Yo;rewrite(f_equal globals Frame:globals prior=globals y);exact Hp.
- exact(Ygbf x d ls rt ca(proj1(path_mapped _ _ _ _ M At))LocalKey Enter).
Qed.
End QcMU.

Module QcMV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJj QZ1 Qbcc Qbce Qbc7 Qjd QrX Qan Qcb QXU QaN Qme QRG Qd5 QQ Qbm Qfv QaR QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).


Import alignment.




Import QJ QcMU QcMT Qhh QU QaI Qke QtX Qb6 Qac.
Theorem Yi8D(h en:S)second bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Scratch h ->reached(Yff second)h YbB en ->
w2n YG<=w2n bs ->
(forall early prior,evaluate(creation_cut early second,h)=(None,prior) ->
Yam prior bs pl rows n bo arr tx log builder msg fence first) ->
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca.
Proof.
intros M ScratchH At Floor Tables.
destruct(Yi8C second h en M At)as(u&prior&ca&Path&Cut&Hp&Room&Arg).
destruct(YXl second h en(proj1 M)At)as(pre&Exec&Entry).
pose proof(Tables false pre Exec)as Now.
pose proof(Tables true prior Cut)as(hp&old&fresh&warm&L).
pose proof(Yc0 prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_&Al&Limit&BT&Th&Fm&Msg&Top&FH&_).
specialize(Room Limit).
destruct(YgdA h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' &_&B' &_).
pose proof Now as(endp&os&fs&ws&Pend&_&Cap&_&_&_&_&_&Bs&Ts&_).
pose proof(Yc0 pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YHS prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(Ys0 prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(YqN prior pre bs pl rows n bo arr tx log builder msg fence first ca
(Yab ca(n2w 24))old fresh warm L New(Ylo ca _)ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.

destruct(YgdF prior pre bs pl rows n bo arr tx log builder msg fence first ca
(Yab ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)as(Bot&Region).
exists ca;split;[exact Arg|].
exact(Yb9 pre en bs tx msg fence first ca(Ya1 pre en _ _ _ _ _ Entry)
(conj Al(conj Bot Region))).
Qed.
End QcMV.

Module QcMW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYG QbbM QbbP QbbL Qb1I Q6n Qke Qb3A QZ Qap Qbr QaN Qbm QA1 Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Local Abbreviation cut_body:=(before_mark gc_m1 YbB).
Example Yi8E:checked_binding_spine account_mark YgZY cut_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi8F(en x:S)site args:
code en=Yi ->reached cut_body en site x ->YN site(strlit "get_account")args ->
caller_path account_mark sender_site x YbB en/\args=sender_args.
Proof.
intros C At Here.
assert(Mark:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgZY YWS _ Yi8E en x site C At Mark)as Path.
change(caller_path account_mark site x(before_mark gc_m1 YbB)en)in Path.
rewrite YgZj in Path|-*.
cbn[before_mark gc_m1 YfZm sender_read size_guard]in Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfS0 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfS0 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3A.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfS0 _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfS0 _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
assert(Ends:forall q z,caller_path account_mark site x q z ->account_mark q=true ->site=q/\x=z).
{ intros q z H On;inversion H;subst;try congruence;split;reflexivity. }
destruct(Ends _ _ Last eq_refl)as(-> & ->).
split.
- eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
- exact(eq_sym(proj2 Here)).
Qed.

Lemma Yi8G(s t:S)ev:YH ev ->YIk s t ev ->Y7J s t ev.
Proof.
intros(Lo&Hi&_) (G&D&B&W).
refine(conj D(conj B(conj _ _))).
- intros k In;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMW.

Module QcMX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbQ QYG QbbM QbbP QbbL QbdQ Qka Q6n Qke Qax Qb3A QbU QaN QQ Qbm Qab QJ Qac QN QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import ListNotations.
Definition Yi8H(p:prog 64):bool:=
match p with Seq(panLang.Call _ f[Var Local k])_=>
bool_decide(f=strlit "warm_address") &&bool_decide(k=strlit "contract_address")
|_=>false end.
Definition Yi8I:=Eval vm_compute in grow_bad Yi8H[]20.
Definition Yi8J f:=negb(Ydr Yi8I f).
Example warming_closed:forallb(YaG Yi8H Yi8J)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warming_spine:checked_sequence_spine Yi8H Yi8J YbB=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi8K(s w:S)k sh f args b:
caller_path Yi8H YgH w(DecCall k sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path Yi8H YgH w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.

Lemma warming_origin(en w:S):
mapped en ->reached YbB en YgH w ->
exists x p ls rt rv z,caller_path account_mark sender_site x YbB en/\
QJ.entry_call x(strlit "get_account")sender_args p ls rt/\
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\Yl w=Yl z/\
FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
Proof.
intros M At.
pose proof(sequence_spine_path Yi8H Yi8J warming_closed YbB warming_spine en w YgH(proj1 M)At eq_refl)as Path.
rewrite YgZj in Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfS0 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfS0 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3A.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfS0 _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfS0 _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).

set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
assert(AtX:caller_path account_mark sender_site x YbB en).
{ rewrite YgZj;unfold x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.

}
rewrite sender_binding in Last.
destruct(Yi8K _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Next).
exists x,p,ls,rt,rv,z;refine(conj AtX(conj Enter(conj Run _))).
rewrite YgZn in Next.
destruct(Yi8K _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Tail).
assert(Cx:code x=Yi)by exact(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ AtX))).
assert(Cz:code z=Yi).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_&_&_&_&_&_&Code&_).
rewrite Code;exact Cx. }
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
pose proof(YgZo post t _ _ _ _ Cz E Call)as Frame.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3A.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3A.YUS _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgZr _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcMX.

Module QcMY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QYG QbfV Qef Qb6 Qka QY QT Qke QcLx QcMW QcMX QcLg Qan QaJ QZ QbF Qap QaF QgL Quo QQ QbT Qa8 Qab QA1 QZs QVg Q5v Qai QJ Qac Qaa QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QSs Qjd QbdQ QcLv Qhh QcLh Qly.
Definition warm_sender(h:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first sp,
YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev/\
w2n YG<=w2n bs/\Yaj bs tx/\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\
Yj h ev 168=Yj h msg 152.

Definition Y5C(h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,
YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev/\
w2n YG<=w2n bs/\Yaj bs tx/\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\
Yj h ev 168=Yj h msg 152.

Definition Y9b(s:S)ev bs tx msg fence first ca:=exists pl rows n bo arr log builder,
YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjK s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.

Theorem Yi8L input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped h ->Y5C h ev bs tx msg fence first ->reached YbB h YgH w ->
Yi4p w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->
YjK h msg 152 ->Y9b w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylm bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi61 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfo z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4q w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjK w msg 152).
{ apply(Y4k z w msg Frame);apply Linked;apply(Y4k x c msg eq_refl).
refine(Yi5j h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YsV c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8H Yi8J warming_closed YbB warming_spine h w YgH(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelV(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb9 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb9 c z bs tx msg fence first ca Move
(Yb9 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YRA h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylm bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIF input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.

Theorem Yi8M input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped h ->Y5C h ev bs tx msg fence first ->reached YbB h YgH w ->
Yi4p w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->
YjK h msg 152 ->Yi4s w ev).
Proof.
intros D start U P Site Rd Run Low M Sender Reach.
destruct(Yi8L input ctxt s0 k lower a u h w ev bs tx msg fence first
D U P Site Rd Run Low M Sender Reach)as(Row&Reads).
split;[exact Row|].
intros ca K C Tr.
destruct(Reads ca K C Tr)as(pl&rows&n&bo&arr&log&builder&Facts).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca;exact Facts.
Qed.
End QcMY.

Module QcMZ.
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

Import Base.
Import Qbg QhY Qbc6 QJj QJs QyK QT Qon QcM0 QbEU Qkd Qan QcA QZ Qap QbU Qcb QXU QqH QpW Qyx QQ QjE Qe8 Qbm QeF Qab Qao QJ Qbw Qag Qbz Qkw QN QG Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yi8N(start e:S)ev rec(second:bool):
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
Yb4 e Yc8 Yc7 YG ->
(second=false ->forall site args,YN site(strlit "get_account")args ->
YcE(creation_prefix second)e(rjbL e ev rec)site(strlit "get_account")args) ->
YdW(creation_prefix second)e(rjbL e ev rec)(creation_prefix second).
Proof.
intros Cs Root M Fe Gap Layout Writers.
pose proof(Yi6B e ev rec second M Layout Fe Gap)as Pair.
set(o:=e).
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).

enough(Scan:forall n q,Yj3(pair_store second n)(effect_function(YgbZ second)5)q=true ->
YdW(creation_prefix second)e Q q)by exact(Scan _ _(Ygba second)).
intros n;induction n using lt_wf_ind.
intros stmt Check.
refine(YAa(creation_prefix second)e Q T _(YoW _ _ Q T(YgbZ second)_ M 5)M(pair_store second n)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.

unfold YgbZ in B;rewrite !orb_true_iff in B;destruct B as[[Core|Cr]|[Ex|Ga]].
4:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
exact(Writers Off site args Here x p ls rt r0 z At Ix Enter Body Fl). }
3:{ apply bool_decide_spec in Ex;subst f.
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFm start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl). }
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfZj in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }

apply andb_true_iff in Core as[B Disabled];apply Bool.negb_true_iff in Disabled.
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
6:congruence.
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].

- intros q Sp.
destruct(Ypt q)eqn:L.
+intros x r0 z At Ix Body Fl;destruct q;try discriminate L.
exact(Yfys x z o ev rec _ _ r0 L Fe Gap Ix Body Fl).
+destruct(Ygbb _ _ _ Sp L)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End QcMZ.

Module QcMa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QYG QbfV Qef QT Qke QcLL QcMW QbF Qap Qbr QaF QgL QQ Qab QA1 QZs QVg Q5v QXy QN Qa2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Definition Yi8O(h:S):=exists ev bs pl rows n bo arr tx log builder msg fence first,
YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev.

Lemma sender_runtime(h:S):mapped h ->Yi8O h ->
YSV(before_mark gc_m1 YbB)h(strlit "get_account")Y5T.
Proof.
intros M(ev&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Fr&Ev&Emp&Idx&Target)
site args x p ls rt Here Route Enter.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YQ2 x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcMa.

Module QcMb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj QT QcLu Qke QcM4 QU Qhh Qbc7 QcMV QkE QcMY QY Qac QcMT QcMZ QcLy QcMa QcM3 Qan QaJ Qap Qcb QXU QpW QQ Qa8 QVg Qai QJ Qbw Qag Qaa QN QG QtX QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yi8P input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YdW(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(Yff d)e YbB en ->Yi8O en/\
(Yj e ev 168=Yj e msg 152 ->Y5C en ev bs tx msg fence first) /\
Yi5h e en msg/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8N start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi3h input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5g start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YXl d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6M e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6N input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yy HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi63 ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y4k pre en msg Frame(Links H))|]. refine(Yi8D e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcMb.

Module QcMc.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.
Import words.
Import QbdM Qbr Qch QbRI QbU Qaa Qa7 Qf5 Qk5 Qbm Qag.
Local Opaque evaluate Yi guestAst.
Import Qke.
Section Cut.
Variables(stop target:prog 64->bool) (allowed:funname->bool).
 
Fixpoint enclosing_cut(p:prog 64):option(prog 64):=
if stop p then Some p else if target p then None else
match p with
|Seq a b=>if excludes_site target allowed a then enclosing_cut b else None
|Dec _ _ _ b=>enclosing_cut b
|DecCall _ _ f _ b=>if allowed f then enclosing_cut b else None
|_=>None end.
Hypothesis closed:forallb(YaG target allowed)(functions guestAst)=true.
Lemma Yi8Q {F} p:forall cut,enclosing_cut p=Some cut ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->target goal=true ->
exists u,reached p s cut u/\reached cut u goal t.
Proof.
induction p;intros cut Q st last goal C Reach Mark;
cbn[enclosing_cut]in Q;destruct(stop _)eqn:Off in Q.
all:try solve[injection Q as<-;exists st;exact(conj(reached_root _ _)Reach)].
all:destruct(target _)eqn:No in Q;try discriminate Q.
all:destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|];
pose proof(Yfb _ _ _ _ C Edge)as Cu.
- inversion Edge;subst.
destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(excludes_site _ _ _)eqn:L in Q;[|discriminate Q].
inversion Edge;subst.
+pose proof(YaT target allowed closed _ _ _ _ Cu L Tail);congruence.
+destruct(IHp2 _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(allowed _)eqn:A in Q;[|discriminate Q].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq target allowed closed _ _ _ _ _ _ C E A)as Bad end.
pose proof(YaT target allowed closed _ _ _ _ Cu Bad Tail);congruence.
+destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
Qed.
End Cut.

Import string.
Import ListNotations.
Definition Yi8R(p:prog 64):bool:=
match p with
|Seq(panLang.Call _ f _)(Seq(panLang.Store _ _)_)=>bool_decide(f=strlit "increment_nonce")
|Dec k One _ _=>bool_decide(k=strlit "reservoir")
|_=>false end.
Definition Yi8S:=Eval vm_compute in grow_bad Yi8R[]20.
Definition Yi8T f:=negb(Ydr Yi8S f).
Example nonce_safe_closed:forallb(YaG Yi8R Yi8T)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_common_cut:enclosing_cut gc_m2 Yi8R Yi8T YbB=Some gc_t2.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi8U {F}(en u:state 64 F)branch:
code en=Yi ->reached YbB en branch u ->
(branch=gc_col \/branch=YcR) ->
exists v,reached YbB en gc_t2 v/\reached gc_t2 v branch u.
Proof.
intros C At Arms.
refine(Yi8Q gc_m2 Yi8R Yi8T nonce_safe_closed _ _ nonce_common_cut en u branch C At _).
destruct Arms as[->| ->];reflexivity.
Qed.

Import QBY QbH Qaf.
Local Definition Yi8V(p:prog 64):=
match p with
|Seq a b=>excludes_site Yi8R Yi8T a&&excludes_site Yi8R Yi8T b
|Dec _ _ _ b=>excludes_site Yi8R Yi8T b
|panLang.Skip=>true
|_=>false end.
Local Lemma Yi8W {F}(s t:state 64 F)p q:
Yi8V p=true ->code s=Yi ->reached p s q t ->Yi8R q=true ->t=s.
Proof.
intros Check C At Mark.
destruct(Ya2 _ _ _ _ At)as[[_ E]|(a&u&Edge&Within)];[symmetry;exact E|].
pose proof(Yfb _ _ _ _ C Edge)as Cu.
destruct p;try discriminate Check;cbn[Yi8V]in Check;inversion Edge;subst;
try apply andb_true_iff in Check as[H1 H2];exfalso;
match goal with H:excludes_site _ _ ?p=true,R:reached ?p _ _ _|- _=>
pose proof(YaT Yi8R Yi8T nonce_safe_closed _ _ _ _ Cu H R);congruence end.
Qed.

Local Lemma Yi8X {F} g a b(s y:state 64 F)p:
child_run(If g a b)s p y ->y=s/\(p=a \/p=b).
Proof.
intro Edge;inversion Edge;subst;split;[reflexivity|].
match goal with|- (if ?cond then _ else _)=_ \/_=>destruct cond;auto end.
Qed.
Lemma Yi8Y(en u:state 64 HostMemory.HostMemory)branch:
code en=Yi ->reached YbB en branch u ->
(branch=gc_col \/branch=YcR) ->reached YbB en gc_t2 u.
Proof.
intros C At Arms.
destruct(Yi8U en u branch C At Arms)as(v&R&Tail).
assert(Mark:Yi8R branch=true)by(destruct Arms as[->| ->];reflexivity).
pose proof(YP _ _ C _ _ R)as Cv.
enough(u=v)by(now subst u).
rewrite(proj2 gc_cut2)in Tail.
destruct(Ya2 _ _ _ _ Tail)as[[_ Eq]|(q&x&Edge&Within)];[symmetry;exact Eq|].
pose proof(Yfb _ _ _ _ Cv Edge)as Cx.
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- destruct(Ya2 _ _ _ _ Within)as[[_ Eq]|(p&y&Choose&More)];[symmetry;exact Eq|].
destruct(Yi8X _ _ _ _ _ _ Choose)as(-> & [->| ->]).
+exact(Yi8W _ _ gc_col _ eq_refl Cv More Mark).
+exact(Yi8W _ _ panLang.Skip _ eq_refl Cv More Mark).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval v gc_c2)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(False_rect _(YghS v x Run))|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exact(Yi8W _ _ YcR _ eq_refl Cv Within Mark).
Qed.

Import QcMX QbdQ.
Definition Yi8Z:=Eval vm_compute in grow_bad gc_m2[]20.
Definition Yi8a f:=negb(Ydr Yi8Z f).
Example collision_safe_closed:forallb(YaG gc_m2 Yi8a)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example before_collision:enclosing_cut Yi8H gc_m2 Yi8a YbB=Some YgH.
Proof. vm_compute;reflexivity. Qed.
Example collision_spine:checked_sequence_spine gc_m2 Yi8a YgH=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yi8b(en u:state 64 HostMemory.HostMemory)branch:
code en=Yi ->reached YbB en branch u ->
(branch=gc_col \/branch=YcR) ->
exists w,reached YbB en YgH w/\caller_path gc_m2 gc_t2 u YgH w.
Proof.
intros C At Arms.
pose proof(Yi8Y en u branch C At Arms)as Hit.
destruct(Yi8Q Yi8H gc_m2 Yi8a collision_safe_closed _ _ before_collision
en u gc_t2 C Hit eq_refl)as(w&Enter&Path).
exists w;exact(conj Enter(sequence_spine_path gc_m2 Yi8a collision_safe_closed _ collision_spine
w u gc_t2(YP _ _ C _ _ Enter)Path eq_refl)).
Qed.
End QcMc.

Module QcMd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJj QVs Qb1I Qke Qax QbU Qbr Qck Qbm Qao QJ Qac QN QtX QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import QcMT QcMc QZ1 QDW QXU Qam Qaf Qaa Qbx Qbl.

Example handler_nonce_cut d:
enclosing_cut Yi88 Yi8R Yi8T(Yff d)=Some(YCs d).
Proof. destruct d;vm_compute;reflexivity. Qed.

Example after_start_clear:excludes_site Yi8R Yi8T QDW.after_started=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi8c d(e t:S):
code e=Yi ->reached(Yff d)e YcR t ->
exists en,reached(Yff d)e YbB en/\reached YbB en YcR t.
Proof.
intros C At.
destruct(Yi8Q Yi88 Yi8R Yi8T nonce_safe_closed _ _(handler_nonce_cut d)
e t YcR C At eq_refl)as(x&Enter&Path).
pose proof(YP _ _ C _ _ Enter)as Cx.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(b&y&Edge&Within)];[discriminate Bad|].
pose proof(Yfb _ _ _ _ Cx Edge)as Cy.
pose proof(reached_child _ _ _ _ _ _ Enter Edge)as R.
unfold YCs in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
destruct H as(vs&_&Lookup&_);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx YfZi Lookup)as Body;subst b end.
eexists;exact(conj R Within).
- exfalso;pose proof(YaT Yi8R Yi8T nonce_safe_closed _ _ _ _ Cy after_start_clear Within)as Bad.
discriminate Bad.
Qed.
End QcMd.

Module QcMe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QRD Qef Qb6 QY QcLs QrX Qan QZ Qap QaF QgL QakJ Quo Qme Qd5 QA1 Q5v Qac QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import Qbbz.
Lemma Yi8d(x z:S)bs pl rows n bo arr tx log builder msg fence first hp stop rec:
window_output x z hp stop bs rec ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yb6 x z bs tx msg fence first.
Proof.
intros Out(RM&Cache&Idx).
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc0 x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(window_low _ _ _ _ _ _ Out a
(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)
(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(unfold YgbE;cbn[List.map List.In];tauto))as BG.
pose proof(G(strlit "ts")ltac:(unfold YgbE;cbn[List.map List.In];tauto))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(YqN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(YdgH x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(YZl x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
exact Pass.
Qed.
End QcMe.

Module QcMf.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QbK Qbby Qbbz Qcv QT Qa3 Qau QQ4 Qan Qdo Qaj Qdy QfQ QQ QcB Qab Qai Qg7 Qaf Qao QJ Qcq QJ8 QN QG Qb3M Qad Qae.

Import Qbc0 QcLZ Qbc4 Qbbp Qb9E Qb9J Qnw QaI QbNG QFs Qsu Qkb QkE Qaa Qac Qap Qsz QU QbT Qgr Qbw QQl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Import QcMe QgL Qbbv Qbbs Qb6 Qef QaR QaA Quo Qnx QaF QkP QA1.

Import Qb9H Qbbz QY QZ Qaq.
Theorem Yi8e input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye2 s bs 72 20 key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Yj t msg 32=Yj s msg 32/\
YF t ev/\YdR t bs pl rows n bo arr tx log builder msg fence first/\
YeP s t bs tx msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(f_equal(fun z=>Yj z msg 32)Eq)|].
split;[unfold YF;rewrite(f_equal globals Eq:globals t=globals s);exact Act|].
split;[exact(Yfo s t _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)|].
intros X R;exists X;exact(conj(Ya1 s t _ _ _ _ _ Eq X R)(fun _ _ H=>H)). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YnC s x bs 72 20 key Ex Bk)as Bx.
pose proof(Ygb6 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfo s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YwR ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YwR;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgbN input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi8d a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(Yfo y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
{ assert(E:Yj y msg 32=Yj x msg 32).
{ unfold Yj;refine(Yf5v x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark
fence(w2n first-w2n fence)_(or_intror(conj eq_refl eq_refl))_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Yj in*;rewrite(f_equal memory Et:memory t=memory b),
(window_low _ _ _ _ _ _ Out(msg+n2w 32)%w),
(f_equal memory Ea:memory a=memory y),E,(f_equal memory Ex:memory x=memory s);[reflexivity| |];
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
- unfold YF;rewrite(f_equal globals Et:globals t=globals b).
rewrite(window_globals _ _ _ _ _ _ Out _(or_introl eq_refl)),Ka by(unfold YwR;cbn[List.map List.In];tauto).
rewrite(f_equal globals Ex:globals x=globals s);exact Act.
- split;[exact(Yfo b t _ _ _ _ _ _ _ _ _ _ _ _ Et Ib)|].
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yid x bs tx msg fence first O X R
(Ya1 s x _ _ _ _ _ Ex X Old))as Joined.
assert(Y:Y7 y bs tx msg fence first Both).
{ refine(proj1(Ygb2 x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined _ _ _)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
exists Both;split;[|intros;now right].
exact(Ya1 b t _ _ _ _ _ Et Both
(Pass Both(Ya1 y a _ _ _ _ _ Ea Both Y))).
Qed.
End QcMf.

Module QcMg.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjl Qeb QbJ QaB QT QU Qnk Qap QSs QbEX QFs Qbr Qaj QbNG QVe Qsu QpW QQ QbT Qbm Q9Q QMe Qc5 Qab Qai Qaf Qao QOh QJ Qgr Qac Qbo QgB Qnx Qaa QaI QN QkE Qqd Qnw QG QaQ Qam QaiZ Qaj3.

Import QcLK QVg Qsz Q8J Qkb QaJ Qa2 QhT QaU Qbw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcLL QcLa QcLb Qbbp Qe8 Qfd QbT Qgr Qaa Qnx Qan QaI QU Qsu.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Import QcMf QcLx QgL Qhh Qef QbZW QkP Qb6 QSs QaF Quo Qa8.

Import QY.
Theorem Yi8f input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Yj z msg 32=Yj en msg 32/\
YF z ev/\YdR z bs pl rows n bo arr tx log builder msg fence first/\
YeP en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb9 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi61 input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfo mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb9 e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YT4 mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(YsV e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YKC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Yi8e input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key
(YnC mid x _ _ _ _ eq_refl Bk)Ixx)as(MsgKeep&ActL&IL&Move).
split.
{ unfold Yj;rewrite(f_equal memory Frame:memory z=memory last).
exact(eq_trans MsgKeep(Cells 32 ltac:(lia))). }
split;[unfold YF;rewrite(f_equal globals Frame:globals z=globals last);exact ActL|].
split;[exact(Yfo last z _ _ _ _ _ _ _ _ _ _ _ _ Frame IL)|].
intros X R.
pose proof(Pass X(Ya1 en e _ _ _ _ _ eq_refl X R))as Rm.
destruct(Move X(Ya1 mid x _ _ _ _ _ eq_refl X Rm))as(Y&Ry&Keep).
exists Y;exact(conj(Ya1 last z _ _ _ _ _ Frame Y Ry)Keep).
Qed.

Theorem Yi8g input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
YF z ev/\YdR z bs pl rows n bo arr tx log builder msg fence first/\
YeP en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
exact(proj2(Yi8f input ctxt s0 k en z ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix)).
Qed.
End QcMg.

Module QcMh.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbbT QUv QT QcLp Qke QcLc QcLd QcLL QcLq QcLh QcLg QaJ Qbr QQ QbT Qab Qai QjV QJ Qjh Qaa QN Qa2 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import QBY QYG QME QN7 QaF QyR Qao Qel QU Qac.

Definition nonce_part(hit:bool):=if hit then gc_col else before_mark Ysg YcR.

 
Lemma Yi8h(s x:S)ev hit q args:
mapped s ->YF s ev ->
lreach(nonce_part hit)s q x ->YN q(strlit "increment_nonce")args ->
gas_step s x ev/\YY8 s x/\args=sender_args.
Proof.
intros M A R Here.
assert(Head:forall tail u,lreach(Seq YZw tail)u q x ->
hasc(strlit "increment_nonce")tail=false ->u=x/\args=sender_args).
{ intros tail u Path Clear.
destruct(YeD _ _ _ _ _ Path)as[[->_]|[N|(z&_&Z)]].
- contradiction.
- destruct(YGK _ _ _ _ _ _ N)as(-> & ->);exact(conj eq_refl(eq_sym(proj2 Here))).
- exfalso;exact(YgA _ _ _ _ _ _ Z Here Clear). }
destruct hit.
- change(lreach(Seq YZw(nonce_tail true))s q x)in R.
pose proof(Head _ _ R ltac:(vm_compute;reflexivity))as(-> & ->);repeat split;intros;reflexivity.
- set(slot:=match YcR with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcR with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
set(tail:=before_mark Ysg(nonce_tail false)).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq YZw tail)))s q x)in R.
destruct(YlP _ _ _ _ _ _ _ R)as[[->_]|(v&_&_&Path)];[contradiction|].
destruct(YeD _ _ _ _ _ Path)as[[->_]|[N|(u&Write&Z)]].
+contradiction.
+exfalso;exact(YgA _ _ _ _ _ _ N Here ltac:(vm_compute;reflexivity)).
+pose proof(Head _ _ Z ltac:(vm_compute;reflexivity))as(-> & ->).
assert(G:Ygab ev store)by(apply Ygae;vm_compute;reflexivity).
destruct(G(set_var(strlit "reservoir")v s)x None M A(or_introl eq_refl)Write)as(Step&Loc).
split;[exact Step|split;[|reflexivity]].
intros k I;rewrite(Loc eq_refl k I);unfold set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
Qed.
End QcMh.

Module QcMi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QYG QbfV Qef Qb6 Qka QY QT Qke QcLx QcMW QcMX QcLg Qan QaJ QZ QbF Qap QaF QgL Quo QQ QbT Qa8 Qab QA1 QZs QVg Q5v Qai QJ Qac Qaa QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QSs Qjd QbdQ QcLv Qhh QcLh Qly QcMh Qa2 Qsz QME QN7 QcLM QcLL Qao QhT QaI QbLz QaC Qaz.

Definition Yi8i(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,
YH ev/\YF s ev/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")addr/\Ycv bs tx msg fence first s addr.

Lemma nonce_read(s:S)hit:
mapped s ->Yi8i s ->
YSV(nonce_part hit)s(strlit "increment_nonce")Yi41 ->
YSV(nonce_part hit)s(strlit "increment_nonce")Yi42.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0)
Edits site args x p ls rt Here Route Enter.
destruct(Yi8h s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Edits site _ x p ls rt Here Route Enter)as Edit.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct Edit as[Edit|Indexed];[left|now right].
split;[|exact Edit].
assert(Outer:Y7J s x ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first s x
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A))))as Read.
pose proof(Ylm bs tx msg fence first s x addr Pass Key0)as Key.
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Read)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Read))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Read Low))).
- left;left;exact(conj(proj1(proj2(proj2 Read)))High).
- right;exact Res. }


set(c:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj(proj1(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Read))
(conj(readable_frame true x c tx addr eq_refl Phase)Addr)).
Qed.
End QcMi.

Module QcMj.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ QbJ QME QUv Qhh QN7 Qb6 QT QU QcLY QcLh QZ QaF Quo QQ QA1 Q5v Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import QcMg QcMi Qef Qa8 Qan QgL Qap.

Definition Yi8j(s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,
w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ycb s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\
Yaj bs tx/\YH ev/\YF s ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.

Lemma Yi8k input ctxt s0 k lower(s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yi8j s ->
QJ.entry_call s(strlit "account_deployable")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
Yi8i(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8g input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb9 s en bs tx msg fence first ca Enter Created)
(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yfo z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)(conj _ _)))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylm bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.

Lemma Yi8l(s t:S)ev:
Yi8j s ->YF s ev ->gas_step s t ev ->YY8 s t ->Yi8j t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y7J s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YRA s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _ _))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ylm bs tx msg fence first s t sender Pass Key).
Qed.
End QcMj.

Module QcMk.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ QbJ QME QUv Qhh QN7 Qb6 QT QU QcLY QcLh QZ QaF Quo QQ QA1 Q5v Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import QcMj Qef Qa8 Qan QgL Qap.
Lemma Yi8m input ctxt s0 k lower(s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yi8j s ->
QJ.entry_call s(strlit "is_account_alive")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
Yi8j(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4a input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post&Pass&Scratch).
pose proof(Yb9 en z bs tx msg fence first ca Pass
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfo z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb9 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _ _)))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y5r en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylm bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya1 z q _ _ _ _ _ eq_refl X(Pass X(Ya1 s en _ _ _ _ _ eq_refl X R))).
Qed.
End QcMk.

Module QcMl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QME QUv QN7 QcLh QaF QQ Qbm QjV Qao Qjh QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Import QbbT QcMc Qke QJ Qaa Qbr Q6n Qb3A Qka QaN.
Definition Yi8n ev(p:prog 64):=forall(s u:S),
mapped s ->YF s ev ->caller_path gc_m2 gc_t2 u p s ->
exists x,reached p s YFW x/\gas_step s x ev/\YY8 s x/\
caller_path gc_m2 gc_t2 u YFW x.

Lemma nonce_decl ev k sh e q:~YgaY k ->Yi8n ev q ->Yi8n ev(Dec k sh e q).
Proof.
intros Ne Q s u M Act Route.
destruct(YfS0 _ _ _ _ _ _ _ _ Route eq_refl)as(v&E&Shape&Rest).
destruct(Q(set_var k v s)u M Act Rest)as(x&At&G&L&A).
exists x;split.
- eapply Yn;[eapply reached_child;[apply reached_root|apply dec_run;[exact E|exact Shape]]|exact At].
- split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma Yi8o ev p q:Ygab ev p ->gc_m2(Seq p q)=false ->
Yi8n ev q ->Yi8n ev(Seq p q).
Proof.
intros Gas Off Q s u M Act Route.
destruct(Qb3A.path_seq _ _ _ _ _ _ Route Off)as(z&Run&Rest).
destruct(Gas s z None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Az:YF z ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q z u(YQ _ _ _ _ Run M)Az Rest)as(x&At&H&L&A).
exists x;split.
- exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Run))At).
- exact(conj(Ygaa _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))A)).
Qed.

Theorem Yi8p ev:Yi8n ev YSD.
Proof.
apply nonce_decl;[unfold YgaY;intros[H|H];discriminate H|].
apply Yi8o.
- apply gas_if,Ygaf;[apply Ygad;unfold YgaY;intros[H|H];discriminate H|apply Ygac].
- reflexivity.
- apply nonce_decl;[unfold YgaY;intros[H|H];discriminate H|].
apply nonce_decl;[unfold YgaY;intros[H|H];discriminate H|].
apply Yi8o;[apply Ygae;vm_compute;reflexivity|reflexivity|].
change(Yi8n ev YFW).
intros s u M A R;exists s;split;[apply reached_root|split;[repeat split;intros;reflexivity|]].
split;[unfold YY8;intros;reflexivity|exact R].
Qed.

Import QcMk QcMi QcMj QaJ QG QbT Qai Qab.
Lemma Ye5v(s w:S)k sh f args b:
caller_path gc_m2 gc_t2 w(DecCall k sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
shape_of v=sh/\shape_of v=rt/\
caller_path gc_m2 gc_t2 w b(set_var k v(set_locals(locals s)mid)).
Proof.
intros Path;inversion Path;subst;do 5 eexists;repeat split;first[eassumption|reflexivity].
Qed.

Theorem Yi8q input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped en ->reached YbB en branch t ->(branch=gc_col \/branch=YcR) ->
(forall w s,reached YbB en YgH w ->evaluate(YtF,w)=(None,s) ->Yi8j s) ->
Yi8i t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8b en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Yga4,Yga8 in E,Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye5v _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi8m input ctxt s0 k lower s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
_&_&_&_&_&_&Active&_).
destruct(Yi8p ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi8l q x ev Post Active Gas Names)as X.
unfold YFW in PathX,Reach.
destruct(Ye5v _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&_&_&End).
pose proof(Qb3A.YUS _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
exact(Yi8k input ctxt s0 k lower x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)).
Qed.
End QcMl.

Module QcMm.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbJ QUv Qhh Qb6 QY QT QU Qke QcLd QcLL QcLf QcLg Qly Qan QcA Qap Qbr QaF QgL Quo Qsz QQ Qab QVg Qbn QjV QJ Qac Qbz Qjh QN Qa2 Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qa8 Qef QcLh QcMj QFs.
Lemma Yi8r(s t:S)ev:mapped s ->Yi4s s ev ->
evaluate(YtF,s)=(None,t) ->Yi8j t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&
Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read)Run.
destruct(Y6S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names&KeyT&It&Move).
destruct(Yi4n s t ev(Yaa(memory s)ev 168)ca M K Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)
as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(Ylm bs tx msg fence first s t sender Move Read))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YV4 en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YV4 en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcMm.

Module QcMn.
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

Import Base.
Import SourceSemantics Parameters.
Import QJj Qch Qpm QjP QT QU QbEW Qke QVy QyR Qb3 Qap QbM QDW QQ1 QXU Qkb Qsu QpW QaN QQ Qbm Qab QJ Qbw Qac Qaa QN QG QRT Qav Q8J.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Yi8s {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
YdW(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(Yh guestFn_op_create)e YbB en ->Yhyh e ev rec en) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(Yh guestFn_op_create)e YcR u2/\qbb e ev rec u2/\
evaluate(YcR,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgF _ _ _ _ YfZh _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfZq u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypa e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyj en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YgV e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMp post w' e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ysl QDW.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YgV e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfzI u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QDW.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

Theorem Yi8t {F}(start e t:state 64 F)ev rec ex:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
YdW(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(Yh guestFn_op_create)e YbB en ->Yhyh e ev rec en) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
(forall u2 last2 exn,reached(Yh guestFn_op_create)e YcR u2 ->qbb e ev rec u2 ->
evaluate(YcR,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDo _ _ _ YfZh _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfZp _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfZq u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypa e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yhyk en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YgV e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YgV e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyj en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YgV e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMp post w' e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ysl QDW.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YgV e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfzI u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.

Theorem Yi8u {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
YdW(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(Yh guestFn_op_create2)e YbB en ->Yhyh e ev rec en) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(Yh guestFn_op_create2)e YcR u2/\qbb e ev rec u2/\
evaluate(YcR,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgF _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfZw u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypa e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyj en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YgV e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMp post w' e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ysl QDW.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YgV e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfzI u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QDW.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

Theorem Yi8v {F}(start e t:state 64 F)ev rec ex:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
YdW(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(Yh guestFn_op_create2)e YbB en ->Yhyh e ev rec en) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
(forall u2 last2 exn,reached(Yh guestFn_op_create2)e YcR u2 ->qbb e ev rec u2 ->
evaluate(YcR,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDo _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfZp _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfZw u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypa e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yhyk en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YgV e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YgV e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyj en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YgV e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMp post w' e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ysl QDW.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YgV e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfzI u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QcMn.

Module QcMo.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import SourceAllocation.

Import BBCall QtI Qqk QJj Qpm QT QU Qke QbEV QcMn QbRF Qj8 Qb3 QaJ Qap Qf5 QbM Qaj Qkb Qsu QpW QQ Qbm Qab QJ Qbw Qac Qag Qiu Qaa QN QG Qd8 QtX Qav.
Import Q8J.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition pair_ready(d:bool) {F}(e:state 64 F)ev rec:=
YdW(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
(forall en,reached(Yff d)e YbB en ->Yhyh e ev rec en) /\
(forall u2 last2 exn,reached(Yff d)e YcR u2 ->qbb e ev rec u2 ->
evaluate(YcR,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).

Theorem Yi8w {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(Ya0 s(n2w 240)) ->
pair_ready false e ev rec) ->
evaluate(YA,s)=(None,t) ->
(Ydw s t ev rec/\Yad t ev) \/(exists z,Y5u s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiO YA s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YgBM s t ev rec(n2w 240)(fun z=>Y5u s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w 240)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydw s z ev rec/\YiG z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yer t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yen t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZr _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8s start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZs _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8t start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

Theorem Yi8x {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(Ya0 s(n2w 245)) ->
pair_ready true e ev rec) ->
evaluate(YA,s)=(None,t) ->
(Ydw s t ev rec/\Yad t ev) \/(exists z,Y5u s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiO YA s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YgBM s t ev rec(n2w 245)(fun z=>Y5u s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w 245)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydw s z ev rec/\YiG z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yer t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yen t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZr _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8u start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZs _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8v start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

 






 
End QcMo.

Module QcMp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA QaB QY QT QU QaH QQ Qaw Qbb Qac Qag QJ QlS Qoh QcD QaI Qaq Qas QaQ Qad Qbt QaW.

Import QN.

Import QzR QFs Qg7 Qdo Qa3 Qe8 QbLz Q8J QkY.
Import Parameters.
Open Scope N_scope.

Local Abbreviation mark_created:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdX 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:mark_created=Seq created_mark marked_return.
Proof. reflexivity. Qed.
End QcMp.

Module QcMq.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QdF Qch QjP QT Qke Q8J QcLL QcLO QEF QcLM QyR QaJ Qap Qbr Qaj QCd Qkb Qsu Qsz QQ Qe8 Qab Qai Qao QJ QhT Qaa QN Qa2 QG QRT Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QU QcMp QcLV QkY QbLz QaI Qaz QaC QbJ QbNG QkE QFs Qg7 Qa3.
End QcMq.

Module QcMr.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr Q8J.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz Qef QY Qgr Q7X QcMI QkP.

Import Qkz.
 

Import QtU QcMS Qke QbEU QbEW QXU Qb3 Qkb Qsu QQ.

Import QtX QJj QcMZ QcMo QbEJ Qj2 Qah Qau Qcb Qan.
Definition Yi8y(d:bool) {F}(e:state 64 F)ev rec:=
(d=false ->forall site args,YN site(strlit "get_account")args ->
YcE(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\
(forall en,reached(Yff d)e YbB en ->Yhyh e ev rec en) /\
(forall u2 last2 exn,reached(Yff d)e YcR u2 ->qbb e ev rec u2 ->
evaluate(YcR,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).

Definition pair_entries {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start YA s ->evaluate(YA,s)=(None,u) ->lower<=clock u ->
Yay s ev rec ->YH ev ->w2n rec+104<=w2n ev ->
(reached YA s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(Ya0 s(n2w 240)) ->Yi8y false e ev rec) /\
(reached YA s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(Ya0 s(n2w 245)) ->Yi8y true e ev rec).
End QcMr.

Module QcMs.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr Q8J.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz QY Qgr Q7X QcMI QkP.

Import Qkz.
 

Import QtU QcMS Qke QbEU QbEW QXU Qb3 Qkb Qsu QQ.

Import QtX QJj QcMZ QcMo QbEJ Qj2 Qah Qau Qcb Qan.

Import QcMr Qag QcLu Qd8 Quo Qav QbM Qc4 Qqk Qef.



Definition Yi8z(d:bool) {F}(e:state 64 F)ev rec:=
(forall en,reached(Yff d)e YbB en ->Yhyh e ev rec en) /\
(forall u2 last2 exn,reached(Yff d)e YcR u2 ->qbb e ev rec u2 ->
evaluate(YcR,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End QcMs.

Module QcMt.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr Q8J.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz QY Qgr Q7X QcMI QkP.

Import Qkz.
 

Import QtU QcMS Qke QbEU QbEW QXU Qb3 Qkb Qsu QQ.

Import QtX QJj QcMZ QcMo QbEJ Qj2 Qah Qau Qcb Qan.

Import QcMr Qag QcLu Qd8 Quo Qav QbM Qc4 Qqk Qef.

Import QcMs Qaa QcLL QhT QcLK QcLc QcLd QcLM QcLQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcMt.

Module QcMu.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr Q8J.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz QY Qgr Q7X QcMI QkP.

Import Qkz.
 

Import QtU QcMS Qke QbEU QbEW QXU Qb3 Qkb Qsu QQ.

Import QtX QJj QcMZ QcMo QbEJ Qj2 Qah Qau Qcb Qan.

Import QcMr Qag QcLu Qd8 Quo Qav QbM Qc4 Qqk Qef.

Import QcMs Qaa QcLL QhT QcLK QcLc QcLd QcLM QcLQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcMt QcMq QyR QkY.
End QcMu.

Module QcMv.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW.
Import QeC BBCall QfA BBCopy QtI Qqk QkN Qef QcLX Qb5 Qdg QvQ Qke QcLc Q8J QcLd QcLL QcMb QcLM QcMo QcMq QcMa QcLQ QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qbr Qaj QaM QgL QcDy Q0n QbEJ Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qa8 Qjo QjS Qab QVg Qai QaE QjJ Qer Qew QdK QJ Qac Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMs QcMu QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition Yi90 ev(en:RunState):=
YSV(before_mark gc_m1 YbB)en(strlit "get_account")Y5T/\
(forall s,reached YbB en gc_col s ->YSV gc_col s(strlit "increment_nonce")Yi42) /\
(forall s,reached YbB en YgH s ->let root:=before_mark gc_m2 YgH in
Yi4p s ev/\
YSV root s(strlit "is_account_alive")Y5T/\
YSV root s(strlit "account_deployable")deploy_seed).

Definition inputs92(d:bool) (e:RunState)ev rec:=
(forall en,reached(Yff d)e YbB en ->Yi90 ev en) /\
(forall u2,reached(Yff d)e YcR u2 ->tail_sites e ev rec u2).

Lemma Yi91 input ctxt s0 k lower(a u e:RunState)ev rec d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->reached YA a(Yff d)e ->
inputs92 d e ev rec ->Yi8z d e ev rec.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
split.
2:{ intros u2 last2 exn At I Run.
exact(Yi4E input ctxt s0 k lower a u u2 last2 e ev rec exn
D U P Site(Yn _ _ _ _ _ _ Rd At)Body Low Fr Gap(T u2 At)I Run). }
intros en At.
destruct(G en At)as(Get&Inc&Others).
pose proof(Yn _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site R))as Me.
split;[|split].
- intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
exact(Yi3x input ctxt s0 k lower a u en e ev rec gc_m1 YbB site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YO4 in Name;apply bool_decide_spec in Name;subst f.
exact(Yi44 input ctxt s0 k lower a u s e ev rec gc_col site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(Yi4r s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(Yi4h input ctxt s0 k lower a u s e ev rec gc_m2 YgH site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(Yi4f input ctxt s0 k lower a u s e ev rec gc_m2 YgH site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcMv.

Module QcMw.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW.
Import QeC BBCall QfA BBCopy QtI Qqk QkN Qef QcLX Qb5 Qdg QvQ Qke QcLc Q8J QcLd QcLL QcMb QcLM QcMo QcMq QcMa QcLQ QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qbr Qaj QaM QgL QcDy Q0n QbEJ Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qa8 Qjo QjS Qab QVg Qai QaE QjJ Qer Qew QdK QJ Qac Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMs QcMu QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QcMv QcMY QY QcLv QcLh QcLr Qly Qhh QU.
End QcMw.

Module QcMx.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW.
Import QeC BBCall QfA BBCopy QtI Qqk QkN Qef QcLX Qb5 Qdg QvQ Qke QcLc Q8J QcLd QcLL QcMb QcLM QcMo QcMq QcMa QcLQ QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qbr Qaj QaM QgL QcDy Q0n QbEJ Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qa8 Qjo QjS Qab QVg Qai QaE QjJ Qer Qew QdK QJ Qac Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMs QcMu QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QcMv QcMY QY QcLv QcLh QcLr Qly Qhh QU.

Import QcMw Qid QbRQ QcO Qbid QcA Qb8 QaF Qjj.

 
Lemma Yi92(s:RunState)ev rec msg bs pl rows n bo arr tx log builder other fence first:
YlU bs pl rows n bo arr tx log builder other fence first s ->
Yay s ev rec ->Yj s ev 168=Yj s msg 152 ->
YjK s msg 152.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&Mem)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
destruct(Ygre s bs pl rows n bo arr tx log builder other fence first ev a b Mem)as(_&_&A&_).
destruct Mem as(_&_&Link&_).
intros hp P;destruct(A hp P)as(q&H&R).
exists q;split;[|exact R].
rewrite<-L,<-H,!Ybp,Link;reflexivity.
Qed.
End QcMx.

Module QcMy.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW.
Import QeC BBCall QfA BBCopy QtI Qqk QkN Qef QcLX Qb5 Qdg QvQ Qke QcLc Q8J QcLd QcLL QcMb QcLM QcMo QcMq QcMa QcLQ QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qbr Qaj QaM QgL QcDy Q0n QbEJ Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qa8 Qjo QjS Qab QVg Qai QaE QjJ Qer Qew QdK QJ Qac Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMs QcMu QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QcMv QcMY QY QcLv QcLh QcLr Qly Qhh QU.

Import QcMw Qid QbRQ QcO Qbid QcA Qb8 QaF Qjj.

Import QcMx QcMh QcMi QcMl QcMd QcMm QyR QkY.
Definition Yi93(d:bool)(e:RunState):=
(forall en,reached(Yff d)e YbB en ->
forall s,reached YbB en gc_col s ->YSV gc_col s(strlit "increment_nonce")Yi41) /\
(forall u2,reached(Yff d)e YcR u2 ->
YSV(before_mark Ysg YcR)u2(strlit "increment_nonce")Yi41/\
forall w last ex,tail_active u2 ->reached YcR u2 YhO w ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4T w).
End QcMy.

Module QcMz.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qch QjP QT Qke Q8J QcLL QcLO QEF QcLM QyR QaJ Qap Qbr Qaj QCd Qkb Qsu Qsz QQ Qe8 Qab Qai Qao QJ QhT Qaa QN Qa2 QG QRT Qam QaN Qac QaB QcLQ QgB.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark Ysg YcR).
Lemma Yi94 input ctxt s0 k lower(a u h last o:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YcR h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YSV prefix h(strlit "increment_nonce")Yi42 ->qbb o ev rec h ->
evaluate(YcR,h)=(Some(panSem.Return v),last) ->
exists w mid,reached YcR h YhO w/\qbb o ev rec w/\
evaluate(YhO,w)=(None,mid) /\Yl last=Yl mid.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
assert(W:Yhyd o ev rec prefix h YSu).
{ intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4D input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi48 input ctxt s0 k lower a u h o ev rec Ysg YcR site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YgF _ _ _ _ sc_cut _ _ _ _ _(reached_root YcR h)Run)as(w&lst&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhye h pre o ev rec _ None YSu tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(Ypa o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(YaD YhO _ _ _ _ eq_refl Bind)as(m&Sc&Ret).
exists w,m;exact(conj(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(conj Iw(conj Sc(eq_trans Exit(YjD _ _ _ _ Ret))))).
Qed.
End QcMz.

Module QvM.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ.
Import Qid QbRQ QeC Qjj BBCall QfA BBCopy QtI Qqk QkN Qef QcLX Qb5 Qdg QvQ QY Qke QcLr QcMb QcLv QcMd QcMl QcMi QcMm QcMo QcMq QcMa QcLh QcMY QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qaj QaM QcO QwN QgL QcDy Q0n QbEJ QbEK Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qjo QjS Qab Qai QaE QjJ Qer Qew QdK QJ Qac Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMv QcMx QcMy QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition Yi95(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi93 d e.

Import Qvh.
Theorem Yi96 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->Yi95 start lower ->
Yi6U start lower(fun v=>v=240 \/v=245) (Y5u).
Proof.
intros D start U P AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.

assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi92 a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Ready:forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
reached QG.entry_call start(Yff d)e ->
Yl e=Yl a ->pair_ready d e ev rec).
{ intros d e Op Handler Root Ea.
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8P input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
split;[exact Prefix|].
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(Yff d)e YbB en ->reached YbB en YgH w ->
Yi4p w ev/\Yi4s w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi8M input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y4k a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Yff d)e YbB en ->reached YbB en branch t ->
(branch=gc_col \/branch=YcR) ->Yi8i t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi8q input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi8r w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
apply(Yi91 input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler).
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi4x w ev Mw Seed)|]].
exact(Yi5U input ctxt s0 k lower a u w ev D U P Site
(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi8c d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcR AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4Y input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))
Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
destruct Eop as[E|E].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi8w start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>Ready false e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi8x start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>Ready true e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.

Theorem Yi97 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->Yi95 start lower ->YgBv start lower ->YgBm start lower.
Proof.
intros D start U P AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg7E start x y u pc Bx Run Ey P2).
exact(Yi96 input ctxt s0 k lower D U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz).
Qed.
End QvM.

Module QSh.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.
Import string.
Import QBd Qke QyR QjP QfX QRd.
Import ListNotations.
Definition start_mark(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "start_child")|_=>false end.
Definition Yi98 f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";
"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";
"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";
"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example start_excluded:forallb(YaG start_mark Yi98)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Inductive start_spine:prog 64->Prop:=
|start_here:start_spine YUp
|start_dec k sh e b:start_spine b ->start_spine(Dec k sh e b)
|start_seq a b:Ysg(Seq a b)=false ->excludes_site start_mark Yi98 a=true ->start_spine b ->start_spine(Seq a b)
|start_bind k sh f args b:Yi98 f=true ->start_spine b ->start_spine(DecCall k sh f args b).
Example start_spine_checked:start_spine YcR.
Proof.
repeat first[apply start_here|apply start_dec|apply start_seq;[reflexivity|vm_compute;reflexivity|]|apply start_bind;[vm_compute;reflexivity|]].
Qed.

Lemma Yi99 {F} s f args b ls rt w:
code s=Yi ->QJ.entry_call s f args b ls rt ->Yi98 f=true ->
reached b(set_locals ls(dec_clock s))YhO(w:state 64 F) ->False.
Proof.
intros C Ent A R.
pose proof(Yeq start_mark Yi98 start_excluded _ _ _ _ _ _ C Ent A)as No.
pose proof(YaT start_mark Yi98 start_excluded b(set_locals ls(dec_clock s))_ _ C No R)as Bad.
change(true=false)in Bad;discriminate Bad.
Qed.

Lemma Yi9A {F} p(s w:state 64 F):
start_spine p ->code s=Yi ->reached p s YhO w ->caller_path Ysg YUp w p s.
Proof.
intros Sp;revert s;induction Sp;intros s C Reach;
destruct(Ya2 _ _ _ _ Reach)as[(Bad&_)|(q&u&Edge&Tail)];try discriminate Bad;
pose proof(Yfb _ _ _ _ C Edge)as Cu.
- unfold YUp in Edge;inversion Edge;subst.
+destruct(Ya2 _ _ _ _ Tail)as[(_& ->)|(b&v&Enter&Next)];[apply at_mark;reflexivity|].
unfold YhO in Enter;inversion Enter;subst;exfalso.
eapply Yi99;[exact C|eassumption|vm_compute;reflexivity|exact Next].
+destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(b&v&Enter&Next)];[discriminate Bad|inversion Enter].
- inversion Edge;subst;eapply after_dec;[reflexivity|eassumption|reflexivity|eapply IHSp;eassumption].
- inversion Edge;subst.
+pose proof(YaT start_mark Yi98 start_excluded _ _ _ _ Cu H0 Tail)as Bad.
change(true=false)in Bad;discriminate Bad.
+eapply after_seq;[exact H|eassumption|eapply IHSp;eassumption].
- inversion Edge;subst.
+exfalso;eapply Yi99;[exact C|eassumption|exact H|exact Tail].
+eapply after_bind;first[reflexivity|eassumption|eapply IHSp;eassumption].
Qed.

Example begin_excluded:forallb(YaG Ysg Yi98)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example begin_spine:checked_spine Ysg Yi98 YcR=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi9B {F}(s w t:state 64 F):
code s=Yi ->reached YcR s YhO w ->reached YcR s YUp t ->w=t.
Proof.
intros C At Other.
exact(YccF Ysg Yi98 begin_excluded YcR s w t YUp begin_spine C
eq_refl(cut_path_reaches _ _ _ _ _(Yi9A _ _ _ start_spine_checked C At))Other).
Qed.
Lemma Yi9C {F}(s w last:state 64 F)ex:
code s=Yi ->reached YcR s YhO w ->
evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
exists t,evaluate(YcR,s)=(Some(Exception(strlit "EvmErr")ex),t).
Proof.
intros C At Run.
assert(B:evaluate(YUp,w)=(Some(Exception(strlit "EvmErr")ex),last)).
{ unfold YUp;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run;reflexivity. }
destruct(YjO _ _ _ _ _(Yi9A _ _ _ start_spine_checked C At)_ _ B)as(t&Done&_).
now exists t.
Qed.
End QSh.

Module QQG.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QME Qhh QBd QN7 QBY Qef QU Qke Qan QZ Qap QaF Qu4 QCd QQ QA1 QJ QN QdF Qad Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Definition Yi9D(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca sender,
YH ev/\YF s ev/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca.

Lemma Yi9E(s t:S)ev:
Yi9D s ev ->gas_step s t ev ->YY8 s t ->Yi9D t ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&
Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Y7J s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ylm bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(YRA s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Yr0 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.

Lemma Yi9F(s t:S)ev r:
mapped s ->YF s ev ->YqE r ->evaluate(YcR,s)=(r,t) ->
exists u last,reached YcR s(YMv false)u/\gas_step s u ev/\YY8 s u/\
evaluate(YMv false,u)=(r,last).
Proof.
intros M A F Run.
set(slot:=match YcR with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcR with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YMv false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YMv false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached YcR s(Seq store(YMv false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Ygab ev store)by(apply Ygae;vm_compute;reflexivity).
assert(L:YY8 s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(Tail)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End QQG.

Module QQA.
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
Import QbYd Qhh QXq QbeX Qya Qbex QbYR QbeN Qef QCe Qb6 QeE QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT Qab Qai QJ Qac Qag Qaa QN QdF QG Qaq Qbp Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi9G input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first/\
Yb6 en t bs tx msg fence first/\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YVU input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yow tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgU6 en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&Msg).
pose proof(YgUU en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as Step.
exact(conj(conj New(conj Index(conj Floor All)))(conj(fun X H=>proj1(proj2 Step X H))Msg)).
- destruct(Yghw en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&Keep&High&Msg).
exact(conj(conj New(conj Index(conj Floor All)))(conj Keep Msg)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem Yi9H input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall a,YB msg 176 a ->memory t a=memory s a) /\
Tables t/\Yb6 s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z/\Yb6 s z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory s a)).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb9 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb6 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YZ6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YYJ input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb9 g z _ _ _ _ _ _ Keep Created).
- split;[|intros a C;rewrite(Words a C),(f_equal memory E:memory g=memory s);reflexivity].
exact(YeL s g z _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb9 z u _ _ _ _ _ _(fun X H=>proj1(Yxt z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi9G input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final&Keep&Wlast).
split.
{ intros a C;rewrite(f_equal memory End:memory t=memory last),(Wlast a C).
rewrite(table_older_words _ _ _ _ Frame a);[exact(Wz a C)|].
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yo in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
unfold YB in C;lia. }
split;[exact(Yel last t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy End)(f_equal memaddrs End)(f_equal be End)Final)|].
refine(YeL s z t _ _ _ _ _ Rz _).
refine(YeL z u t _ _ _ _ _(fun X H=>proj1(Yxt z u _ _ _ _ _ hp top Frame X H))_).
exact(YeL u last t _ _ _ _ _ Keep(Ya1 last t _ _ _ _ _ End)).
Qed.

Theorem Yi9I input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t/\Yb6 s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
exact(proj2(Yi9H input ctxt initial k d s t ca lower bs pl rows n bo arr tx log builder msg fence first ret
D Root Rd U P M I Addr K J Floor Call Time)).
Qed.
End QQA.

Module QcN0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh QQQ QBd QRy QPc QBY QY QU Qke QcLW QSh QyR Qb3 Qan Qap Qbh QaF QQ Qab QJ Qaa QmS QN QdF Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yi9J(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex:
mapped s ->reached YcR s YhO w ->reached YcR s(nonce_tail false)a ->
evaluate(nonce_tail false,a)=(Some(Exception(strlit "EvmErr")ex),stop) ->
YH ev ->Yay s ev rec ->YYK s a ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->
Ycb a bs tx msg fence first ca ->Yi4T w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New.
assert(Flow:YqE(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yghl a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiB x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9B s w site(proj1 M)Sc Site)as ->.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
refine(conj(YgiF a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To _))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(Yb9 a site bs tx msg fence first ca _ New).
intros owns R.
refine(YiS a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End QcN0.

Module QcN1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh QQQ QBd QRy QPc QBY QY QU Qke QcLW QSh QyR Qb3 Qan Qap Qbh QaF QQ Qab QJ Qaa QmS QN QdF Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb6 Qef.
Definition Yi9K(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca sender sp fp,
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca/\
Yj s m 16=panSem.Word sender/\Ycv bs tx msg fence first s sender/\
Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\
w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).

Definition Yi9L(s w:S):=
Yi9K w/\exists a,reached YcR s(nonce_tail false)a/\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr").

Theorem Yi9M(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:
mapped s ->reached YcR s YhO w ->reached YcR s(nonce_tail false)a ->
evaluate(nonce_tail false,a)=(Some(panSem.Return v),stop) ->
YH ev ->Yay s ev rec ->YYK s a ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->
Ycb a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->Yi9L s w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New Read.
assert(Flow:YqE(Some(panSem.Return v)))by(left;now exists v).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yghl a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiB x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9B s w site(proj1 M)Sc Site)as ->.
split.
2:{ exists a;split;[exact Path|rewrite Gl,FLOOKUP_UPDATE;reflexivity]. }
assert(Keep:Yb6 a site bs tx msg fence first).
{ intros owns R.
refine(YiS a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
refine(conj(YgiF a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(Yb9 a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yb9 a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qhh Qya QBd QBY Qef Qb6 QeE QU Qke QQG QIG QcLW QEF QQA QcN0 QSh QyR Qb3 QaJ Qaj QQ QbT Qab Qai QJ Qaa QN QkE QG.

Import ListNotations.


Theorem Yi9N input ctxt s0 k lower(d u s w last:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d YcR s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
Yi9D s ev ->Yay s ev rec ->
reached YcR s YhO w ->evaluate(YcR,s)=(Some(panSem.Return v),last) ->
Yi9L s w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.

assert(Flow:YqE(Some(panSem.Return v)))by(left;now exists v).
destruct(Yi9F s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9E s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&
Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YghU x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ynz x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb9 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9I input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(Ynz fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb9 en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9M s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(YeV s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(Yi3y en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yb9 fin after _ _ _ _ _ _(Ya1 fin after _ _ _ _ _ Out)
(Yb9 en fin _ _ _ _ _ _ Keep R)).
Qed.
End QcN1.

Module QcN2.
Import Base.
Import words.
Import panSem.
Import QaA QY QjI QZ QaH Qb9 Qbj QaI QTr Qaq Qas QaQ Qad QlF QaW QeP Qcp.

Import Qbbz Qee Qbs.
Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yi9O {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp stop rec:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
window_output s t hp stop bs rec ->
YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec).
Proof.
intros Tables[Ptr Stop Al(Span&Limit)G Domain Byte Keep High]Floor Rows.
assert(Owned:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&Before&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ apply(YhD s t tx Floor);intros spec Member;exact(RecordCell _(transaction_field_fits spec Member)). }
intros spec Member;destruct(Rows spec Member)as(cap&row&H&Slot&Linked).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YyS s bs pl rows n bo arr tx log builder msg fence first
spec(Yx row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya7 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(Yqr t hp stop row Span).
apply(Yep s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcA s hp _ _ _ _ Contents Low Wide b len Seg)as(Min&Len&Top).
specialize(Apart _ _ b len Owned Seg).
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YB in Cell;apply Keep;lia.
Qed.
End QcN2.

Module QcN3.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QbK Qbby Qbbz Qcv QT Qa3 Qau QQ4 Qan Qdo Qaj Qdy QfQ QQ QcB Qab Qai Qg7 Qaf Qao QJ Qcq QJ8 QN QG Qb3M Qad Qae.

Import Qbc0 QcLZ Qbc4 Qbbp Qb9E Qb9J Qnw QaI QbNG QFs Qsu Qkb QkE Qaa Qac Qap Qsz QU QbT Qgr Qbw QQl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Import QcMe QgL Qbbv Qbbs Qb6 Qef QaR QaA Quo Qnx QaF QkP QA1.

Import QbeY QbeZ QdF Qag QcN2.
Theorem Yi9P input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye2 s bs 72 20 key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Look Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(Yel s t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YnC s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yel s x _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Ex)(f_equal memaddrs Ex)(f_equal be Ex)Ix)as Ixx.
destruct(Yghy x y bs pl rows n bo arr tx log builder msg fence first key r
Mx Ixx Kx(fun hp row=>Yghz x bs 72 20 key hp row Bx)Mark)as(Iy&_).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YwR ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YwR;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgbN input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yel y a _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)Iy)as(Layout&Ind&Fields&Links).
pose proof(Yi9O a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Layout Out Fields Links)as(Tf&Tl).
pose proof(Ygb6 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfo s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Look))as Ly.
destruct(Yi8d a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(Yfo y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Ly))as((Rb&_&Ib) &_).
exact(Yel b t bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Et)(f_equal memaddrs Et)(f_equal be Et)(conj Rb(conj Ib(conj Tf Tl)))).
Qed.
End QcN3.

Module QcN4.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjl Qeb QbJ QaB QT QU Qnk Qap QSs QbEX QFs Qbr Qaj QbNG QVe Qsu QpW QQ QbT Qbm Q9Q QMe Qc5 Qab Qai Qaf Qao QOh QJ Qgr Qac Qbo QgB Qnx Qaa QaI QN QkE Qqd Qnw QG QaQ Qam QaiZ Qaj3.

Import QcLK QVg Qsz Q8J Qkb QaJ Qa2 QhT QaU Qbw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcLL QcLa QcLb Qbbp Qe8 Qfd QbT Qgr Qaa Qnx Qan QaI QU Qsu QcN3 QXq QdF Qag.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Import QcMf QcLx QgL Qhh Qef QbZW QkP Qb6 QSs QaF Quo Qa8.

Theorem Yi9Q input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix Tables.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb9 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi61 input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfo mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb9 e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YT4 mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(YsV e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YKC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YYJ input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yel en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)
eq_refl CeKey Sponge Get ltac:(lia))as(Mid&_).
pose proof(Yi9P input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key
(YnC mid x _ _ _ _ eq_refl Bk)Ixx
(Yel mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Mid))as Final.
exact(Yel last z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)Final).
Qed.
End QcN4.

Module QcN5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QYG QbfV Qef Qb6 Qka QY QT Qke QcLx QcMW QcMX QcLg Qan QaJ QZ QbF Qap QaF QgL Quo QQ QbT Qa8 Qab QA1 QZs QVg Q5v Qai QJ Qac Qaa QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QSs Qjd QbdQ QcLv Qhh QcLh Qly QcMh Qa2 Qsz QME QN7 QcLM QcLL Qao QhT QaI QbLz QaC Qaz.

Import Qu4 Qbp QdF QCe Qae Qag Qad.

Definition Yi9R(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,
YH ev/\YF s ev/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")addr/\Ycv bs tx msg fence first s addr/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.

Lemma Yi9S(s:S)hit:
mapped s ->Yi9R s ->
YSV(nonce_part hit)s(strlit "increment_nonce")Yi41.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0&J&Floor)
site args x p ls rt Here Route Enter.
destruct(Yi8h s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
set(c:=set_locals ls(dec_clock x)).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
assert(F:table_heap_frame s c hp hp).
{ constructor.
- exact Ptr.
- change(Yo x hp);unfold Yo;rewrite G;exact Ptr.
- exact Align.
- split;[apply N.le_refl|exact Lim].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))G).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))G).
- exact D.
- exact B.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia. }
destruct Ix as(R&Reads&Fields&Links).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
refine(conj(Yr0 s c bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links F)
(conj Addr(conj _(conj _ Floor)))).
- destruct Key0 as[Sep|Created];[now left|right].
exact(Yb9 s c _ _ _ _ _ _(fun X H=>proj1(Yxt s c _ _ _ _ _ hp hp F X H))Created).
- change(FLOOKUP(globals x)(strlit "journal")=Some(ValWord log));rewrite G;exact J.
Qed.
End QcN5.

Module QcN6.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ QbJ QME QUv Qhh QN7 Qb6 QT QU QcLY QcLh QZ QaF Quo QQ QA1 Q5v Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import QcMg QcMi Qef Qa8 Qan QgL Qap.

Import QcN4 QcN5 QdF Qu4 Qbp Qad Qae.

Definition Yi9T(d s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,
w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ycb s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\
Yaj bs tx/\YH ev/\YF s ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).

Lemma Yi9U input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yi9T d s ->
QJ.entry_call s(strlit "account_deployable")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
Yi9R(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8g input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb9 s en bs tx msg fence first ca Enter Created)
(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9Q input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb9 s en bs tx msg fence first ca Enter Created)
(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)Floor)))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylm bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.

Lemma Yi9V(d s t:S)ev:
Yi9T d s ->YF s ev ->gas_step s t ev ->YY8 s t ->Yi9T d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y7J s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YRA s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ylm bs tx msg fence first s t sender Pass Key).

+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Yr0 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
End QcN6.

Module QcN7.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbg QD6 Qhh Qb6 QbhE QYi QT QU Qan Qaj QgL Quo QQ QbT Qbm Qab Qai QJ Qac Qaa QN QG Qaz QcLJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import alignment.

Import QbeZ QdF QcN6 Qag QUv QcLY QcLJ Qa2 QbJ Qef QaF Quo Qap Qa8.
Theorem Yi9W input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ycb en bs tx msg fence first key ->Ya en(strlit "addr")key ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka Tables.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.

lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yl z=Yl last)by(rewrite<-Out;reflexivity).
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.

pose proof(Yn _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfo en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 en x bs tx msg fence first key(Ya1 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(Yk3 x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
destruct(Ygi0 input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first key
D Site U P ltac:(lia) (Yel en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)
Floor Arg Tx Bl B)as(Post&_).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
exact(Yel last z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Ez)(f_equal memaddrs Ez)(f_equal be Ez)
(Yel y last _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Post)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi9X input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yi9T d s ->
QJ.entry_call s(strlit "is_account_alive")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
Yi9T d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4a input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post&Pass&Scratch).
pose proof(Yb9 en z bs tx msg fence first ca Pass
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfo z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb9 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y5r en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylm bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya1 z q _ _ _ _ _ eq_refl X(Pass X(Ya1 s en _ _ _ _ _ eq_refl X R))).
- refine(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yi9W input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
End QcN7.

Module QcN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QME QUv QN7 QcLh QaF QQ Qbm QjV Qao Qjh QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Import QbbT QcMc Qke QJ Qaa Qbr Q6n Qb3A Qka QaN QcMk QcMi QcMj QaJ QG QbT Qai Qab QcMl QcN7 QcN6 QcN5 Qya QeE.
Theorem Yi9Y input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped en ->reached YbB en branch t ->(branch=gc_col \/branch=YcR) ->
(forall w s,reached YbB en YgH w ->evaluate(YtF,w)=(None,s) ->Yi9T a s) ->
Yi9R t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8b en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Yga4,Yga8 in E,Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye5v _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9X input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
_&_&_&_&_&_&Active&_).
destruct(Yi8p ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9V a q x ev Post Active Gas Names)as X.
unfold YFW in PathX,Reach.
destruct(Ye5v _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3A.YUS _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(Yi9U input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcN8.

Module QvO.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ.
Import QeC QfA BBCopy QtI QkN Qef Qb5 Qdg QvQ QkY QY Qke QcN5 QcMq QyR QjC Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak Qaj QgL QeA QbB Qcn Qa4 QQ QaL Qjo QjS Qab Qai QaE QjJ Qer Qew QdK QJ Qac QwL Qis Qcy Qaa QN QwO Qxl QAu QG Qat Qwo Qnh QlU QCV QtU QtX QvM.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition Yi9Z(d:bool)(e:RunState):=
(forall en,reached(Yff d)e YbB en ->
forall s,reached YbB en gc_col s ->Yi9R s) /\
(forall u2,reached(Yff d)e YcR u2 ->
Yi9R u2/\
forall w last ex,tail_active u2 ->reached YcR u2 YhO w ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4T w).

Definition Yi9a(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi9Z d e.

Lemma Yi9b start lower:mapped start ->Yi9a start lower ->Yi95 start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9S s true(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9S h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
End QvO.

Module QvR.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ.
Import QeC QfA BBCopy QtI QkN QUv Qef Qb5 Qdg QvQ QkY QY Qke QcN6 QcN8 QcN5 QcMd QcMq QyR QjC Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak Qaj QgL QeA QbB Qcn Qa4 QQ QaL Qjo QjS Qab Qai QaE QjJ Qer Qew QdK QJ Qac QwL Qis Qcy Qaa QN QwO Qxl QAu QG Qat Qwo Qnh QlU QCV QtU QtX QvO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition Yi9c(a:RunState)(d:bool)(e:RunState):=
(forall en,reached(Yff d)e YbB en ->
forall w s,reached YbB en YgH w ->evaluate(YtF,w)=(None,s) ->Yi9T a s) /\
(forall u2,reached(Yff d)e YcR u2 ->
forall w last ex,tail_active u2 ->reached YcR u2 YhO w ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4T w).

Definition Yi9d(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi9c a d e.

Lemma Yi9e input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi9d start lower ->Yi9a start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(Yff d)e YbB en ->
reached YbB en branch t ->(branch=gc_col \/branch=YcR) ->Yi9R t).
{ intros en branch t V R Arms.
exact(Yi9Y input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi8c d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
End QvR.

Module QcN9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QUv Qhh QY QjI QT QU QcLf Qly QZ Qap QgL Quo QQ Qbn Qac Qag Qb9 QzR Qoh Qbj QaI QN Qaq QdF Qas Qnw QaQ Qad Qee Qbt QlF QaW QeP Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma Yi9f {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->(forall spec,List.In spec tx_rows ->YfW s tx spec) ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YbY t tx/\(forall spec,List.In spec tx_rows ->YfW t tx spec).
Proof.
intros Tables Order Links Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yj s msg 152=Word(Yx r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfg _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yj;apply(W _ _ _ L Le End(proj1(Yfg _ _)Away _ _ Own)).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YK2 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(YhD s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->YfW s tx spec ->YfW t tx spec).
{ intros spec Member(cap&q&P&Slot&Row).
unfold Yo in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(Yqr t hp stop q(proj1 Span)).
apply(Yep s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybl s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yx r<>Yx q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yx(old++fresh))(map Yx siblings)(Yx r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
intros spec I;exact(Keep spec I(Links spec I)).
Qed.

Theorem Yi9g {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YtF,s)=(None,t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Tables Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4n s t ev(Yx r)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yx r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YhG s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
destruct(Yel s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Entry)(f_equal memaddrs Entry)(f_equal be Entry)Tables)as(_&_&TF&Links).
destruct(Yi9f en fin bs pl rows n bo arr tx log builder msg fence first(Yx r)ca(n2w 1)rv
Rm TF Links SlotE Me Tab Key V SetCall)as(_&_&Tfin&Lfin).
destruct(Y6S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run)
as(_&_&It&_).
destruct(Yfo t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)as(Rf&_&Read).
exact(Yel fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Exit)(f_equal memaddrs Exit)(f_equal be Exit)(conj Rf(conj Read(conj Tfin Lfin)))).
Qed.
End QcN9.

Module QcNA.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbJ QUv Qhh Qb6 QY QT QU Qke QcLd QcLL QcLf QcLg Qly Qan QcA Qap Qbr QaF QgL Quo Qsz QQ Qab QVg Qbn QjV QJ Qac Qbz Qjh QN Qa2 Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qa8 Qef QcLh QcMj QFs QcN9 QcN6 QdF.
Definition Yi9h(a s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,
YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjK s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Lemma Yi9i(a s t:S)ev:mapped s ->Yi9h a s ev ->
evaluate(YtF,s)=(None,t) ->Yi9T a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&
Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y6S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names&KeyT&It&Move).
destruct(Yi4n s t ev(Yaa(memory s)ev 168)ca M K Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)
as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
pose proof(Yi9g s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(conj(Ylm bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YV4 en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YV4 en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcNA.

Module QvK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ.
Import QeC QfA BBCopy QtI QkN QUv Qef Qb5 Qdg QvQ QkY QY Qke QcN6 QcN8 QcN5 QcMd QcMq QyR QjC Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak Qaj QgL QeA QbB Qcn Qa4 QQ QaL Qjo QjS Qab Qai QaE QjJ Qer Qew QdK QJ Qac QwL Qis Qcy Qaa QN QwO Qxl QAu QG Qat Qwo Qnh QlU QCV QtU QtX QvO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QvR QcNA.
Definition Yi9j(a:RunState)(d:bool)(e:RunState):=
(forall en,reached(Yff d)e YbB en ->
forall w,reached YbB en YgH w ->exists child,Yi9h a w child) /\
(forall u2,reached(Yff d)e YcR u2 ->
forall w last ex,tail_active u2 ->reached YcR u2 YhO w ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4T w).

Definition Yi9k(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi9j a d e.

Lemma Yi9l start lower:mapped start ->Yi9k start lower ->Yi9d start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(Yi9i a w s child(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V R))Ready Warm).
Qed.
End QvK.

Module Q6A.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QYG QbfV Qef Qb6 Qka QY QT Qke QcLx QcMW QcMX QcLg Qan QaJ QZ QbF Qap QaF QgL Quo QQ QbT Qa8 Qab QA1 QZs QVg Q5v Qai QJ Qac Qaa QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QSs Qjd QbdQ QcLv Qhh QcLh Qly QcNA QL3 QXq QdF Qu4 Qbp Qad Qag.
Definition YJm(a h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,
YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev/\
w2n YG<=w2n bs/\Yaj bs tx/\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\
Yj h ev 168=Yj h msg 152/\
Ybu h bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Theorem Yi9m input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped h ->YJm a h ev bs tx msg fence first ->reached YbB h YgH w ->
Yi4p w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->
YjK h msg 152 ->Yi9h a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylm bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi61 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfo z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4q w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjK w msg 152).
{ apply(Y4k z w msg Frame);apply Linked;apply(Y4k x c msg eq_refl).
refine(Yi5j h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YsV c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8H Yi8J warming_closed YbB warming_spine h w YgH(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelV(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb9 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb9 c z bs tx msg fence first ca Move
(Yb9 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YRA h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylm bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yo x hp);unfold Yo;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Yr0 h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yel z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi3i input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YYJ input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIF input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End Q6A.

Module QcNB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj QT QcLu Qke QcM4 QU Qhh Qbc7 QcMV QkE QcMY QY Qac QcMT QcMZ QcLy QcMa QcM3 Qan QaJ Qap Qcb QXU QpW QQ Qa8 QVg Qai QJ Qbw Qag Qaa QN QG QtX QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Q6A Qee QlF QaW QgL.
Lemma Yi9n input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(Yff d)e YbB en ->YbY en tx/\
forall spec,List.In spec tx_rows ->YfW en tx spec) ->
YdW(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(Yff d)e YbB en ->Yi8O en/\
(Yj e ev 168=Yj e msg 152 ->YJm a en ev bs tx msg fence first) /\
Yi5h e en msg/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8N start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi3h input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5g start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YXl d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6M e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6N input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yy HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi63 ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y4k pre en msg Frame(Links H))|]. refine(Yi8D e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F&L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal). }
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcNB.

Module QcNC.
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
Import QbcV QJj Qbty QRD QbcC QbcB Qbc7 QJs QyK QY QT QcLs QcLt QcM0 QcLy QcM1 Qkd Qan Qap Qcb QXU QpW Qyx QQ QeF Qab QA1 Qao QJ Qbw Qag QN QZ QrX QcM2 QG Qad Qae QcLv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcM3 QcN2 Qbbz QdF QdB Qu4 Qbp Q5v.
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).

Definition Yi9o builder(x:S):=rjbL e ev rec x/\(Yi62 ev bs pl rows n bo arr tx log msg fence first builder x/\
Yj x ev 168=Yj e ev 168/\Yj x msg 152=Yj e msg 152/\Yi5h e x msg) /\
Ybu x bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi9p builder(x z:S):
Yi9o builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yj z ev 168=Yj x ev 168 ->Yi9o builder z.
Proof.
intros(Ix&L&R&Reads&Fields&Links)Iz C W.
pose proof(Yi6J e ev rec bs pl rows n bo arr tx log msg fence first builder x z(conj Ix L)Iz C W)as Post.
refine(conj Iz(conj(proj2 Post)_)).
pose proof R as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct C as((D&B&G&Keep) &_).
refine(Yr0 x z bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr| |exact Align|lia| | |exact D|exact B|].
- unfold Yo;rewrite G by(unfold YlS;cbn[List.map List.In];tauto);exact Ptr.
- apply G;unfold YlS;cbn[List.map List.In];tauto.
- apply G;unfold YlS;cbn[List.map List.In];tauto.
- intros a Lo;apply Keep;left;change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Lemma Yi9q builder second early:
mapped e ->Yb4 e Yc8 Yc7 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_cut early second)e(Yi9o builder).
Proof.
intros M Layout Floor Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as(Ix& (Live&A&B0&Link) &R&Reads&Fields&Links).
assert(Window:window_output x z hp(Yab hp size)bs(n2w scratchStart)).
{ destruct Out as[Old New Al Span Glob Dom Byte Keep High].
constructor;try assumption.
- intros name In;apply Glob;unfold YgbE in In;cbn[List.map List.In]in In.
repeat destruct In as[<-|In];try discriminate;contradiction.
- intros q Lo End;apply Keep;lia.
}
destruct(Yi9O x z bs pl rows n bo arr tx log builder msg fence first hp _ _ R Window Fields Links)as(Tf&Tl).
pose proof(Yi65 ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Final.
refine(conj(Yi6A x z e ev rec hp _ Fe Gap Out Ix)
(conj(conj Final _) (conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj Tf Tl))))).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Yc0 x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi65 ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi5j x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P
(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yj.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&Roof&_).
change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc e en second _ M Layout(Ygbd early second e en f args Visit))as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbp x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem Yi9r builder(start:S) (second early:bool):
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->
Yb4 e Yc8 Yc7 YG ->
(second=false ->forall site args,YN site(strlit "get_account")args ->
YcE(creation_prefix second)e(Yi9o builder)site(strlit "get_account")args) ->
YdW(creation_cut early second)e(Yi9o builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yi9q builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=Yi9o builder).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B I;apply(Yi9p builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YQJ x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]).

assert(CheckCut:Yj3(sender_pair second 2)(effect_function(Yi6C second)5)(creation_cut early second)=true)
by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yj3(sender_pair second depth)(effect_function(Yi6C second)5)q=true ->
YdW(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YAa(creation_cut early second)e Q T _(YoW _ _ Q T(Yi6C second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi6K e early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi6K e early second site x _ _ At Here)as(orig&Ro&Co).
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(Yi9p builder x z(conj Ix Len) (YFm start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi6I start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi5a start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhDW in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi9p builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6H ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi9p builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6G ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6D _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcNC.

Module QcND.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj Qef QY QT QcLu QcLx QcLy QcLz QcM3 Qnk Qan QaJ QZ Qap QXU QpW Qsz QQ Qa8 Qab QVg Qai Qao QJ Qbw Qaa QN QkE QG Qam QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QcM4 QcNC QdF QXq QL3.
Lemma Yi9s input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yh guestFn_op_create)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YN site(strlit "get_account")args ->
YcE(creation_prefix false)e(Yi9o e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix&Live&Tables)Enter Body Fl.
pose proof(Yi6N input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args
D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz&Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YrZ a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi66 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yel x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(Yi3i input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(YYJ input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Created Floor Body Time)).
Qed.
End QcND.

Module QcNE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj QT QcLu Qke QcM4 QU Qhh Qbc7 QcMV QkE QcMY QY Qac QcMT QcMZ QcLy QcMa QcM3 Qan QaJ Qap Qcb QXU QpW QQ Qa8 QVg Qai QJ Qbw Qag Qaa QN QG QtX QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Q6A Qee QlF QaW QgL QcNC QcND QdF.
Lemma Yi9t input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YbY e tx ->
(forall spec,List.In spec tx_rows ->YfW e tx spec) ->
forall en,reached(Yff d)e YbB en ->YbY en tx/\
forall spec,List.In spec tx_rows ->YfW en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
destruct(YXl d e en(proj1 M)At)as(pre&Run&Frame).
pose proof(proj1(proj2 Seed))as(Ix&_).
assert(Initial:Yi9o e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))). }
assert(Post:Yi9o e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(Yi9r e ev rec bs pl rows n bo arr tx log msg fence first builder start d false
C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros ->site args Here.
exact(Yi9s input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
exact(proj2(proj2(Yel pre en bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End QcNE.

Module QcNF.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbJ QkP QbbT QUv Qhh Qya QN7 Qef Qb6 QeE QT QU Qke QQG QcMg QcN7 QcN4 QcN6 QcMc QcMl Qb3A QaJ Quo QQ QbT Qbm Qab Qai QJ Qaa QN QdF QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Opaque evaluate Yi dispatcher guestAst.

Import extra.

Import ListNotations.

Lemma Yi9u input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yi9T d s ->
QJ.entry_call s(strlit "account_deployable")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
exists child,Yi9D(set_var(strlit "deployable")val(set_locals(locals s)z))child.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8g input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb9 s en bs tx msg fence first ca Enter Created)
(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9Q input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb9 s en bs tx msg fence first ca Enter Created)
(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:QkP.YeP s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YRA s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ylm bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Theorem Yi9v input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped en ->reached YbB en branch t ->(branch=gc_col \/branch=YcR) ->
(forall w s,reached YbB en YgH w ->evaluate(YtF,w)=(None,s) ->Yi9T a s) ->
exists child,Yi9D t child.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8b en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Yga4,Yga8 in E,Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye5v _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9X input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&
_&_&_&_&_&_&Active&_).
destruct(Yi8p ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9V a q x ev Post Active Gas Names)as X.
unfold YFW in PathX,Reach.
destruct(Ye5v _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3A.YUS _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(Yi9u input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcNF.

Module QcNG.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qhh Qya QBd QBY Qef Qb6 QeE QU Qke QQG QIG QcLW QEF QQA QcN0 QSh QyR Qb3 QaJ Qaj QQ QbT Qab Qai QJ Qaa QN QkE QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Theorem Yi9w input ctxt s0 k lower(d u s w last:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d YcR s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
Yi9D s ev ->Yay s ev rec ->
reached YcR s YhO w ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
Yi4T w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Fault.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
destruct(Yi9C s w last ex(proj1 M)Sc Fault)as(t&Run).
assert(Flow:YqE(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
destruct(Yi9F s t ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9E s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&
Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YghU x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ynz x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb9 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9I input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(Ynz fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb9 en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9J s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka).
- destruct(YeV s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(Yi3y en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
End QcNG.

Module Qu7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ.
Import Qid QbRQ QeC Qjj BBCall QfA BBCopy QtI Qqk QkN Qef QcLX Qb5 Qdg QvQ QY Qke QcLr QcMb QcLv QcMd QcMl QcMi QcMm QcMo QcMq QcMa QcLh QcMY QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qaj QaM QcO QwN QgL QcDy Q0n QbEJ QbEK Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qjo QjS Qab Qai QaE QjJ Qer Qew QdK QJ Qac Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMv QcMx QcMy QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QvK QcNB Q6A QcNA Qee QlF QaW QkY QyR Qcz QbM QaF QcNE QdF QcN6 QUv QcNF QcNG QcMd Qke.
Definition Yi9x(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
YbY a tx/\
(forall spec,List.In spec tx_rows ->YfW a tx spec).

Lemma Yi9y input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->Yi9x start lower ->Yi9k start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi92 a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
pose proof(Ymq start x Yca lower M Base U P eq_refl
(Yn _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(Yi9t input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9n input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Yff d)e YbB en ->
forall w,reached YbB en YgH w ->Yi9h a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9m input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y4k a e msg Ea Init))). }
split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex(child&r&Stack)Sc Fault.
destruct(Yi8c d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbB en YgH b ->evaluate(YtF,b)=(None,s) ->Yi9T a s).
{ intros b s R RunW;exact(Yi9i a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(Yi9v input ctxt s0 k lower a u en h YcR D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)
as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(Yi9w input ctxt s0 k lower a u h w last actual r ex D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
Qed.
End Qu7.

Module Qk0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ.
Import Qid QbRQ QeC Qjj BBCall QfA BBCopy QtI Qqk QkN Qef QcLX Qb5 Qdg QvQ QY Qke QcLr QcMb QcLv QcMd QcMl QcMi QcMm QcMo QcMq QcMa QcLh QcMY QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qaj QaM QcO QwN QgL QcDy Q0n QbEJ QbEK Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qjo QjS Qab Qai QaE QjJ Qer Qew QdK QJ Qac Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMv QcMx QcMy QbRR.
Import QcN1 QcN8 QcN5 Qu7 QvM QvO QvR QvK.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QvK QcNB Q6A QcNA Qee QlF QaW QkY QyR Qcz QbM QaF QcNE QdF QcN6 QUv QcNF QcNG QcMd Qke.
Definition Yi9z(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi93 d e.

Definition YiA0(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi9Z d e.

Lemma YiA1 start lower:mapped start ->YiA0 start lower ->Yi9z start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9S s true(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9S h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.

Definition YiA2(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi9c a d e.

Lemma YiA3 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YiA2 start lower ->YiA0 start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(Yff d)e YbB en ->
reached YbB en branch t ->(branch=gc_col \/branch=YcR) ->Yi9R t).
{ intros en branch t V R Arms.
exact(Yi9Y input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi8c d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.

Definition YiA4(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
Yl e=Yl a ->Yi9j a d e/\
forall h,reached(Yff d)e YcR h ->tail_active h ->
forall w last v,reached YcR h YhO w ->evaluate(YcR,h)=(Some(panSem.Return v),last) ->Yi9L h w.

Lemma YiA5 start lower:mapped start ->YiA4 start lower ->YiA2 start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as((G&T) &_).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(Yi9i a w s child(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V R))Ready Warm).
Qed.

Definition YAv(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
YbY a tx/\
(forall spec,List.In spec tx_rows ->YfW a tx spec).

Lemma YiA6 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YAv start lower ->YiA4 start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi92 a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
pose proof(Ymq start x Yca lower M Base U P eq_refl
(Yn _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(Yi9t input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9n input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Yff d)e YbB en ->
forall w,reached YbB en YgH w ->Yi9h a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9m input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y4k a e msg Ea Init))). }
assert(Both:forall h,reached(Yff d)e YcR h ->tail_active h ->
forall w last v(failed:bool),reached YcR h YhO w ->
(if failed then evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")v),last)else
evaluate(YcR,h)=(Some(panSem.Return v),last)) ->if failed then Yi4T w else Yi9L h w).
{ intros h V(child&r&Stack)w last ex failed Sc Fault.
destruct(Yi8c d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbB en YgH b ->evaluate(YtF,b)=(None,s) ->Yi9T a s).
{ intros b s R RunW;exact(Yi9i a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(Yi9v input ctxt s0 k lower a u en h YcR D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)
as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
destruct failed.
- exact(Yi9w input ctxt s0 k lower a u h w last actual r ex D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
- exact(Yi9N input ctxt s0 k lower a u h w last actual r ex D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault). }
split.
- split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex Act Sc Fault;exact(Both h V Act w last ex true Sc Fault).
- intros h V Act w last v Sc Done;exact(Both h V Act w last v false Sc Done).
Qed.


Lemma YiA7 start lower:YAv start lower ->Yi9x start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop _.
exact(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop).
Qed.
End Qk0.

Module QcNH.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import SourceAllocation.

Import BBCall QtI Qqk QJj Qpm QT QU QbEV QcMn QbRF Qj8 Qb3 QaJ Qap Qf5 QbM Qaj Qkb Qsu QpW QQ Qbm Qab QJ Qbw Qac Qag Qiu Qaa QN QG Qd8 QtX Qav.
Import Q8J QcMo Qke.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Definition YiA8 {F}(s z:state 64 F)ev rec op:=
exists h value t u last,
reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\
evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\
Yl z=Yl t/\reached(Yh(Yaz op))h YcR u/\
qbb s ev rec u/\
evaluate(YcR,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\Yl t=Yl last.

Theorem YiA9 {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(Ya0 s(n2w 240)) ->
pair_ready false e ev rec) ->
evaluate(YA,s)=(None,t) ->
(Ydw s t ev rec/\Yad t ev) \/(exists z,YiA8 s z ev rec 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiO YA s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YgBM s t ev rec(n2w 240)(fun z=>YiA8 s z ev rec 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w 240)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydw s z ev rec/\YiG z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yer t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yen t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZr _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8s start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZs _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8t start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

Theorem YiAA {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(Ya0 s(n2w 245)) ->
pair_ready true e ev rec) ->
evaluate(YA,s)=(None,t) ->
(Ydw s t ev rec/\Yad t ev) \/(exists z,YiA8 s z ev rec 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiO YA s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YgBM s t ev rec(n2w 245)(fun z=>YiA8 s z ev rec 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w 245)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydw s z ev rec/\YiG z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yer t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yen t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZr _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8u start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZs _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8v start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

 
End QcNH.

Module Qs2.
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
Import QkN Qc0M Qc0L Qbr9 Qbr8 Qdg QT QU QeZ QaJ Q5g Qap QbY QaF Qf5 QbM QQ Qbm QaE Qao QJ Qac Qa9S Qiu QN QGL Qat Qgy Qav QDk QaV QY QbT Qc0H.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QRN QkN Qbr8 QbVo Qbv6 QbvY QY Qh7 QfN QbY QaF QbEM QbP QwG QbDP QWI QeN Qba Qi8 Qc0H Qc12 QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Import QDk Qkn Qb3 QAf QZ QgA.

Import Qaa Qab Qc06 Qc0N QcZ.
Local Opaque Yi guestAst.

 
Definition YUk(start d s t:S)ev rec tail lower:=
Yeb s t ev rec/\YfFr(memory t)ev rec tail=true/\
YhOf start d t ev lower/\
exists child fresh kind m,
YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\
kind<>n2w 0/\YiQ t fresh ev rec kind m/\Yad t child.

Theorem YiAB(start s d t:S)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start YA d ->Yl d=Yl s ->
clock t<=clock(snd(evaluate(YA,d))) ->clock t<=clock s ->
YbR start s ->
(forall ev rec tail root stack,YaK s ev rec tail ->Yay s ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad s ev ->
YUk start d s t ev rec tail lower) ->
YbR start t.
Proof.
intros M Base U P Cut Site Eq End T Bank Pub.
pose proof Bank as(ev&rec&tail&root&stack&Live&N&Spill&Launch&Banks&Pl&_).
destruct(proj1 Live)as(E&R&_).
assert(C:YaK s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Pub ev rec tail root stack C Live N Pl)
as(Obs&Parked&Sw&child&fresh&kind&m&Et&Ct&Fr&Sep&Below&NZ&Link&Buf).
destruct(YUV start s t root stack ev rec tail N Spill Launch T Obs)as(Sp&La).
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfFu s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eaddr;rewrite Eaddr,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
destruct(Sw Diff fresh Ct)as(Cap&Origin&Ready).
pose proof(Origin t eq_refl End)as New.
refine(YhO2 start s t ev rec tail child fresh Bank _ C Obs Et Ct Buf _).
- exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YhPj start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep)
(conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+destruct Link as(_&Prev&Kind&_).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+cbn[parked_banks];rewrite Parked,Old;reflexivity.
- intros old top A B;right;exists kind,m;split;[exact NZ|split;[exact Link|]].
refine(YhOZ d t ev fresh lower old top(proj1(path_mapped _ _ _ _ M Site))_ Cap _ B).
+intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6P start st p lower M Base U P Alc(Yn _ _ _ _ _ _ Site Sub)Low).
+rewrite(f_equal(@globals _ _)Eq:globals d=globals s);exact A.
Qed.
End Qs2.

Module QcNI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QTH Ql3 Qah Qax QaJ QZ Qcs QbN QcG Qft QfO Qc8 Qao QJ QaS QaR QN Qkl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example generic_floor_checked:
YjS[]YA=true/\YhI YA=true/\
excludes_site YlQ Yl2 YA=true/\
List.forallb(YaG YgSg writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiAC {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):
code d=Yi ->Y7 d bs tx msg fence first owns ->
reached YA d Ybn s ->
w2n bs<=w2n addr ->YaJ(w2n addr+8)(globals d) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
YaJ(w2n addr+8)(globals s).
Proof.
intros Code(hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&Top&Fit&Bs&_)Site Above Alloc.
destruct generic_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached YA d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
split.
- rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)YA d Ybn s Code ltac:(vm_compute;reflexivity)Site));exact Bs.
- refine(Ym9 YA d _ Code NoReset YgSg Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
End QcNI.

Module QcNJ.
Import QaS.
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
Import QY QT Qd3 QaJ QZ QbF Qap QaF QbGG QQ QbFI Qj3 QJ Qag QcNI Qbz Qaa QaR QN QG Qkl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition quiet_path {F}(d s:state 64 F):=exists f h,
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
reached YA d(Yh f)h/\ reached(Yh f)h Ybn s.
Definition YiAD {F}(d s t:state 64 F):=forall bs tx msg fence first owns,
Y7 d bs tx msg fence first owns ->Yj t msg 32=Yj s msg 32.

Definition quiet_words {F}(d s t:state 64 F):=forall bs tx msg fence first owns,
Y7 d bs tx msg fence first owns ->
forall addr,w2n bs<=w2n addr ->YaJ(w2n addr+8)(globals d) ->memory t addr=memory s addr.

Lemma YiAE {F}(d s t:state 64 F):quiet_words d s t ->YiAD d s t.
Proof.
intros Keep bs tx msg fence first owns R.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&TF&FM&Top&Fit&_).
apply(Keep bs tx msg fence first owns R).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists hp;split;[exact Ptr|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
code d=Yi ->reached QG.entry_call(set_clock k s0)YA d ->
quiet_path d s ->reached Ybn s(Yh guestFn_frame_start)entry ->
mapped entry ->Ybh entry ->YF entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->Yiw entry cm ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
Yy t=Yy final ->
(forall a,w2n a<scratchStart ->memory entry a=memory s a) ->
FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
quiet_words d s t.
Proof.
intros D DispatchCode Site(f&h&Kind&AtH&Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp
bs tx msg fence first owns Rt addr Above Alloc.
destruct(YiAC d s bs tx msg fence first owns addr DispatchCode Rt(Yn _ _ _ _ _ _ AtH Inner)Above Alloc)
as(Name&hp&Heap&Bound&High).
change(w2n Yz)with scratchStart in High.
pose proof(YfeZ input ctxt s0 k f h entry child bs hp addr D
(Yn _ _ _ _ _ _ Site AtH)Kind(Yn _ _ _ _ _ _ Inner Start)
Act Fr(eq_trans Bs Name) (eq_trans Hp Heap)High Above Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:YeC child cr addr).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:Yiw entry(Yaa(memory entry)child 112)).
{ change(Yiw entry(theWord(Yj entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final),
(Yfbp entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End QcNJ.

Module QcNK.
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
Import QPp QbeE QI0 QbeB QbeA QbfT QM1 QbfN QbfM QY QT Qjt QZ Qap Qbh QaF Qaj QbI QQ Qab Qai QJ QaV Qac QoA Qaa QN QdF QG Qkl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiAF(en:S)msg:=
exists bs pl rows n bo arr tx log builder fence first,
sourceBase<=w2n bs/\Ybu en bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
YX4 en en bs tx msg fence first.

Lemma YiAG input ctxt s0 k lower(en entry final:S)child cr cm out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
lower<=clock(snd(evaluate(Ybn,en))) ->YiAF en msg ->
reached Ybn en(Yh guestFn_frame_start)entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->Yyq entry child cr cm ->
transfer_arguments en entry cm ->
(forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
Yj final msg 32=Yj en msg 32.
Proof.
intros D start U P Root Time
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&T&J&Rows)
At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:Yxm en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready))32(or_introl eq_refl)). }
refine(Ygh5 en bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(Ygk7 en bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygh8 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move
(YghB en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgM(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YZM input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End QcNK.

Module QcNL.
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
Import Qbd3 Qc08 Qc09 QQP QbfK QbfN QbfM QY QT Qk4 Qa3 QU QgA Qh7 Qb3 QZ QbF Qap QjU Qbh QaF QU8 QtD QQ QbT QiU Qgp QxW QoQ Qab Qai Qbn QoU Qj3 QJ Qac Qag Qbz QDN Qkg Qaa QN QG Qxm Qkl Qad QQN Qav QPp Qc0A QDk Qc0H Qaj QcA QiT QcZ QaiI QbI Qc0s Qc0m Qd8 Qbss Qgu QbM Qcg Qmi QcNJ QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcNK Qc1X.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybn s ->
mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->(Yl7 s \/YzY s) ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(YzY s ->YhQU s t) /\
((forall root,YzY s ->YiAF s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiQ t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Yl7 s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:Ybh s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yjf ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhO8 s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhOB Ybn s site last msg _(proj1 Ms)Cm R Launch)
as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbI hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YLF;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbI;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGi en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqb en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5c en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YGM en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YTp en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)
as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y2U en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c&r& [= <-] &_&Cr&OldLink).
rewrite Cur in Cr;injection Cr as<-.
assert(Lready:YiQ ready cr ev rec(n2w 1)msg)by(change(YiQ(Yl ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhB7 Ybn s ready endcall cr ev rec(n2w 1)msg mark mark2 rv
After Mr CurR Lready W1 W2 Scalars Resumed)
as(entry&final&out&LocalStart&Men&Ge&Keep&Link&_&_&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YS1 en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)
as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YUN en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeA en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:YzY s ->Yyq entry child cr msg).
{ intro LiveRows.
split.
+apply NNPP;intro Miss.
refine(Ygjr s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbG _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTK en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)
as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Ytv opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV2 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)
as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj(PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
refine(YiAG input ctxt s0 k lower s entry final child cr msg out root
D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(Yiw entry msg \/Yyq entry child cr msg) /\YF final child/\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yeb entry final child cr/\
Yj final child 112=Yj entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:Yiw entry msg).
{ exact(YdEp site entry msg(w2n msg)Room(N.le_refl _)(YzT site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgeG input ctxt s0 k entry final child cr msg out D
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygjv input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode&Ef&CurF&Watch&Pointer).
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y4B child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold YiQ;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yj t msg i=Yj site msg i).
{ intros i I;rewrite<-(Fields i ltac:(lia));unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yq by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D
(Yn _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path
LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry
(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YdEp site entry msg(w2n msg)Room(N.le_refl _)(YzT site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yq;pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia. }
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by
(pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by lia;lia. }
destruct(YdbJ en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)
as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YiL opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YmJ in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yen final t child Final _).
destruct Mode as[Qt0|Paid].
+refine(YhPF input ctxt s0 k entry final child cr out D Hit Men
(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
*assert(Kept:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yq by(cbn in I;intuition lia);lia. }
destruct Placed as(b&h&n&f&top0&W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
*change(Yiw entry(theWord(Yj entry child 112)));rewrite Ptr;exact Qt0.
+assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(proj2(proj2(YhPP input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.

Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybn s ->
mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->(Yl7 s \/YzY s) ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(forall root,YzY s ->YiAF s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiQ t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Yl7 s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.

Lemma YiAH input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybn s ->
mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->(Yl7 s \/YzY s) ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiQ t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Yl7 s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->YiAD d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))
as(child&cr&msg&A&C&F&G&H&L&T&Keep&Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(YiAE d s t(Keep Q d Code At Path)).
Qed.
End QcNL.

Module QcNM.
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
Import Qbd3 Qc08 Qc09 QQP QbfK QbfN QbfM QY QT Qk4 Qa3 QU QgA Qh7 Qb3 QZ QbF Qap QjU Qbh QaF QU8 QtD QQ QbT QiU Qgp QxW QoQ Qab Qai Qbn QoU Qj3 QJ Qac Qag Qbz QDN Qkg Qaa QN QG Qxm Qkl Qad QQN Qav Qc0A QDk Qc0H Qaj QcA QiT QcZ QaiI QbI Qc0s Qc0m Qd8 Qbss Qgu QbM Qcg Qmi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qs2 QcNL Qc0J Qc0M Qc0I Qc0N Qbvy Qbvf QTH QaJ Qbvi Qy3 QbP.
Import ListNotations.

Theorem YiAI input ctxt s0 k lower(d s t u:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Ybn s ->
nested_frames root stack((ev,rec)::tail) ->Yay s ev rec ->
Yad s ev ->Yiq s ev ->Yeb d s ev rec ->
(Yl7 s \/YzY s) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
lower<=clock t ->Yy u=Yy t ->
YUk start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Yv4 input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(YhGf input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(YhHA input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+destruct A as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia].
+intros i I E;subst a;destruct A as([(j&Small&J)|Hi] &_).
*apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
*rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+refine(YhGi s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+split.
*intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(YhOR input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin&Ready&_).
split;[exact(YhOb d t u ev r lower Eq(YhOa input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(YhOe start d u t r _ _ _ At Run(f_equal fst Eq)Origin)|].
intros child A;refine(YhOP t u child r Eq(Ready child _)).
unfold YF in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
*destruct(YiAH input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)
as(child&cr&msg&Act&C&Fc&G&L&Link&_&_&_&B).
exists child,cr,(n2w 1),msg.
unfold YF,YiQ,Yj;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(Yen t u child Eq B)))))))).
Qed.
End QcNM.

Module QcNN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbNc Qag QbNb Q7r QxQ QY Q6n QT QU Qjd QZ Qap QaF Qf5 QaN QQ QjE Qbn QN Qc0 QhR QAh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.




 
Definition YiAJ {F}(a en:state 64 F)ev:=
exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\
(recipient=(ev+n2w 240)%w \/
exists pm,Yj a ev 112=panSem.Word pm/\
(Yg0D ev(pm+n2w 32)%w ->Yj a pm 32=panSem.Word recipient)).

Lemma YiAK {F}(a h en:state 64 F)ev:
Yy h=Yy a ->YiAJ h en ev ->YiAJ a en ev.
Proof.
intros Data;unfold YiAJ,Yj;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.

Lemma YiAL {F}(h u en:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
caller_path YbX tgt u(Yh(Yaz op))h ->
YEh u en ->YiAJ h en ev.
Proof.
intros Op M Fr Ev Path(sender&recipient&Caller&To&LocalTo&_).
destruct(Yg0O h u ev op tgt Op M Fr Ev Path)
as(pm&dest&Ptr&_&Actual&Kind).
unfold Ya in Actual;rewrite LocalTo in Actual;injection Actual as<-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End QcNN.

Module QcNO.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbE Qbds Qkl QbbC QbbD Qch QC2 QjP QY QT QU Qap QaF QOr Qf5 QDW QaN QQ QjE Qaw Qab QaE QoU QJ Qac Qag Qk5 Qa7 QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate Yi.
Import asm.



Definition YiAM {F}(a en:state 64 F)ev:=
exists pm,Yj a ev 112=panSem.Word pm/\YgZ1 en ev pm.

Lemma YiAN {F} op p(a h t en:state 64 F)ev ret:
(op=244 \/op=250) ->Yh(Yaz op)=p ->
mapped h ->YH ev ->YF a ev ->Yy h=Yy a ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
reached p h Ybn en ->YiAM a en ev.
Proof.
intros Op<- M Fr Ev Data Run At.
assert(Args:fst(Ykw(Yh(Yaz op)))=fst(Ykw(Yot op)))
by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yg6 nil(Yh(Yaz op))=
Some(DecCall(strlit "started")One(strlit "generic_call")
(fst(Ykw(Yh(Yaz op))))QDW.after_started))
by(destruct Op as[->| ->];reflexivity).
destruct(YgZ8 op _ h t ret eq_refl Op Args Cut M Run)
as(pre&actual&mid&flag&post&fin&_&_&Entry&_&Recipient&_).
pose proof(YggZ op h en actual Op(proj1 M)At Entry)as<-.
assert(Active:YF h ev)by(unfold YF;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm&Slot&Key).
exists pm;split;[unfold Yj;rewrite<-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End QcNO.

Module QcNP.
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
Import QFa Qhh Qbfh Qef QCe Qtz QY QT Qda Qjt Qan QaJ Qap Qbh QaF QbT Qai QJ Qag Qaa QN QdF QG Qbi QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YiAO input ctxt s0 k lower(d u entry fin:S)child cr m sender key out
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
reached YA d(Yh guestFn_frame_start)entry ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word m ->
Yd7(w2n cr)(globals entry) ->YgM entry child(cr+n2w 103)%w ->
Ybu entry bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Yj entry m 16=panSem.Word sender ->Yj entry m 32=panSem.Word key ->
Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first key ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
Yy u=Yy fin ->
Ycb u bs tx msg fence first key/\
(forall i,List.In i[32;152;160] ->Yj u msg i=Yj entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:Ym1 entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold Yga;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(Ygku entry bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry fin child cr m sender key out D U P
(Yn _ _ _ _ _ _ Site At)Body
(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At Run Body))
(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
Act Cur Fr Low Gap Ptr Order Fresh(conj Tables Id)Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(YbD _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(Yb9 fin u _ _ _ _ _ _ _(Yb9 entry fin _ _ _ _ _ _(proj1(proj2 Post))K)).
intros owns R;exact(proj1(YgRK fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold Yj;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post))i I).
Qed.

Definition YiAP(entry:S)m key:=
Yj entry m 32=panSem.Word key/\
exists bs pl rows n bo arr tx log builder anchor fence first sender,
Ybu entry bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
w2n YG<=w2n bs/\Yj entry m 16=panSem.Word sender/\
Ycv bs tx anchor fence first entry sender/\Ycb entry bs tx anchor fence first key.
End QcNP.

Module QcNQ.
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
Import QFa Qhh Qbfh Qef QCe Qtz QY QT Qda Qjt Qan QaJ Qap Qbh QaF QbT Qai QJ Qag Qaa QN QdF QG Qbi QaW QcNP Qbp Qu4 Qm5 QZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Definition YiAQ {F}(s:state 64 F)m anchor:=
exists bs pl rows n bo arr tx log builder fence first sender key,
Ybu s bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Yj s m 16=panSem.Word sender/\Yj s m 32=panSem.Word key/\
(YcL bs sender \/Ycb s bs tx anchor fence first sender) /\Ycb s bs tx anchor fence first key.

Lemma YiAR(s entry:S)m anchor hp:
table_heap_frame s entry hp hp ->
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj entry m off=Yj s m off) ->
YiAQ s m anchor ->YiAQ entry m anchor.
Proof.
intros Frame J Cells(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&key&
(R&Ix&Fld&Links) &Log&Mark&Send&Recv&A&B).
pose proof(Yr0 s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,Ycb s bs tx anchor fence first k ->Ycb entry bs tx anchor fence first k).
{ intros k K;refine(Yb9 s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxt s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.

Lemma YiAS input ctxt s0 k lower(d u entry fin:S)child cr m key out anchor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
reached YA d(Yh guestFn_frame_start)entry ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word m ->
Yd7(w2n cr)(globals entry) ->YgM entry child(cr+n2w 103)%w ->
YiAQ entry m anchor ->Yj entry m 32=panSem.Word key ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
Yy u=Yy fin ->
(exists bs tx fence first,Ycb u bs tx anchor fence first key) /\
Yj u anchor 32=Yj entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&addr&
Tables&J&Floor&Sent&Addr&Sender&Key)Read Body End.
rewrite Read in Addr;injection Addr as<-.
pose proof(YiAO input ctxt s0 k lower d u entry fin child cr m sender key out
bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap
Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K&Words).
split;[|exact(Words 32(or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.

Lemma YiAT(s entry:S)m anchor hp:
table_heap_frame s entry hp hp ->YiAQ s m anchor ->
Yj entry anchor 32=Yj s anchor 32.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&first&_&_&
((h&_&_&_&H&_&_&_&_&_&Fit&Bound&_) &_) &_).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp);unfold Yj;apply Older;rewrite Yq by lia;lia.
Qed.
End QcNQ.

Module QC7.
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
Import Qhh Qya QQQ Qef Qb6 Qbep QeE QkY QY Qgu QU QcLF QL3 QIG QEF QcLN QQA Qan QaJ QZ Qap Qkb QQ QbT QcN1 Qab Qai QcLS QAe QJ QcNQ Qy3 Qaa QN QkE QdF QG Qae Qaq.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yvu(s:S)(msg:word 64):=
exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca/\
Yj s m 16=panSem.Word sender/\Ycv bs tx msg fence first s sender/\
Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\
w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).

Lemma YiAU(s:S)m msg:
Ya s(strlit "cm")m ->Yvu s msg ->YiAQ s m msg.
Proof.
intros Cm(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&sp&fp&
Tables&J&Floor&Name&Addr&New&Sent&Read&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.

Lemma YiAV(s:S):Yi9K s<->exists msg,Yvu s msg.
Proof.
split.
- intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg&bs&pl&rows&n&bo&arr&tx&log&builder&I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.

Theorem YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
(forall a,YB msg 176 a ->memory z a=memory s a) /\
Ybu z bs pl rows n bo arr tx log builder msg fence first/\
Ycb z bs tx msg fence first ca/\Yb6 s z bs tx msg fence first/\
YYK s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:YYK s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Yghr c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Yghr a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(Yi9H input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi3k input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m
D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(Ynz f z bs pl rows n bo arr tx log builder msg fence first ca F Tf
(Yb9 e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Yb6 s z bs tx msg fence first).
{ intros owns R.
apply(Ya1 f z _ _ _ _ _ F),N,(Ya1 v e _ _ _ _ _ E),Keep,
(Ya1 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya1 s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C),
(f_equal memory E:memory e=memory v),(MarkKeep addr C),
(f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f),
(Yi3y e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yz)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v),
(Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.

Theorem YiAX msg input ctxt s0 k lower(d u s z o:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->mapped s ->reached YA d YfE z ->Yvu s msg ->Ya s(strlit "kind")(n2w 2) ->
(forall key,key=strlit "cm" \/List.In key YfD ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->
evaluate(Yge,s)=(None,z) ->Yiq s ev ->Yvu z msg/\Yiq z ev/\
Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp)Kind Names I Pre Fits.
destruct(YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1 I)))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
split.
2:{ split;[refine(Yi4H s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound0&_).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YB;rewrite Yq by lia;lia. }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d YfE z _ D Root Hit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All R)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact Ms.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End QC7.

Module QcNR.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YHE {F}(s:state 64 F)ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,
YH ev/\YF s ev/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")sender/\(YcL bs sender \/Ycb s bs tx msg fence first sender) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca.

Lemma YiAY(s t:S)ev msg:
YHE s ev msg ->gas_step s t ev ->YY8 s t ->YHE t ev msg.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&
Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Y7J s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ylm bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(YRA s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Yr0 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.

Theorem YiAZ(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:
mapped s ->reached YcR s YhO w ->reached YcR s(nonce_tail false)a ->
evaluate(nonce_tail false,a)=(v,stop) ->YqE v ->
YH ev ->Yay s ev rec ->YYK s a ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->
Ycb a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->Yvu w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yghl a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiB x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9B s w site(proj1 M)Sc Site)as ->.

assert(Keep:Yb6 a site bs tx msg fence first).
{ intros owns R.
refine(YiS a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(YgiF a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(Yb9 a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yb9 a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.

Import ListNotations.

Theorem YiAa msg input ctxt s0 k lower(d u s w last:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d YcR s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
YHE s ev msg ->Yay s ev rec ->
reached YcR s YhO w ->evaluate(YcR,s)=(v,last) ->YqE v ->
Yvu w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.

destruct(Yi9F s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(YiAY s x ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&
Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YghU x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ynz x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb9 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9I input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(Ynz fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb9 en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(YiAZ s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(YeV s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(Yi3y en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yb9 fin after _ _ _ _ _ _(Ya1 fin after _ _ _ _ _ Out)
(Yb9 en fin _ _ _ _ _ _ Keep R)).
Qed.

Theorem YiAb msg input ctxt s0 k lower(d u s w last:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d YcR s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
YHE s ev msg ->Yay s ev rec ->
reached YcR s YhO w ->evaluate(YcR,s)=(Some(panSem.Return v),last) ->
Yvu w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(YiAa msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run
(or_introl(ex_intro _ v eq_refl))).
Qed.

 
Definition YiAc {F}(d u:state 64 F)anchor:=
forall(second:bool)e h ev rec w last,
let handler:=Yh(if second then guestFn_op_create2 else guestFn_op_create)in
reached YA d handler e ->Yl e=Yl d ->
reached handler e YcR h ->qbb d ev rec h ->
reached YcR h YhO w ->
evaluate(YcR,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
Yl u=Yl last ->YHE h ev anchor.
End QcNR.

Module QcNS.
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
Import QT Qhh QY QaJ QaF QJ QN Qag Qap QcNR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YiAd {F}(d u:state 64 F) (key:word 64) :=
forall anchor,YiAc d u anchor ->
exists bs tx fence first,Ycb u bs tx anchor fence first key.

Definition YiAe {F}(d u:state 64 F) :=
exists child fresh m key,
YF u child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\
Yj u fresh 16=panSem.Word(n2w 2) /\Yj u child 112=panSem.Word m/\Yj u fresh 40=panSem.Word m/\Yj u m 32=panSem.Word key/\
w2n child+280<=w2n(m+n2w 32)%w/\YiAd d u key.
End QcNS.

Module QcNT.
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
Import QTH QbfK QY QgA Qb3 QaJ QcNM QcNL QbM Qaj Qs2 QQ QbP Qab Qai QoU QJ Qag Qy3 Qaa QN QG Qkl QcNJ QcNN QcNO QcNS QaF QPp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Definition YiAf {F}(d u:state 64 F)(v:N):=
exists en mid child cm,reached YA d Ybn en/\
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yy u=Yy mid/\YF u child/\
Yj u child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\
transfer_arguments en u cm/\
(forall ev rec,YF d ev ->
FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord rec) ->
Yeb d en ev rec/\Yj u ev 112=Yj en ev 112/\
((v=244 \/v=250) ->YiAD d en u/\YiAM d en ev) /\
(~(v=244 \/v=250) ->YiAJ d en ev)).

 
Definition YiAg {F}(d u:state 64 F)(v:N):=
forall fresh,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) ->
(Yj u fresh 16=panSem.Word(n2w 2) ->(v=240 \/v=245) /\YiAe d u) /\
((v=240 \/v=245) ->Yj u fresh 16=panSem.Word(n2w 2)) /\
(~(v=240 \/v=245) ->YiAf d u v).

Theorem YiAh v input ctxt s0 k lower(d s t u:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Ybn s ->
nested_frames root stack((ev,rec)::tail) ->Yay s ev rec ->
Yad s ev ->Yiq s ev ->Yeb d s ev rec ->
(Yl7 s \/YzY s) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
lower<=clock t ->Yy u=Yy t ->~(v=240 \/v=245) ->
Yay d ev rec ->
((v=244 \/v=250) ->Yl7 s/\quiet_path d s/\YiAM d s ev) ->
(~(v=244 \/v=250) ->YiAJ d s ev) ->
YUk start d d u ev rec tail lower/\YiAg d u v.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq NotCreate Entry Quiet Paid.
split;[exact(YiAI input ctxt s0 k lower d s t u ev rec tail root stack D U P Site At N St Pl Fits Obs Mode Run Time Eq)|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Yv4 input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiAH input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)
as(child&cr&msg&Act&C&Fc&G&L& (_&_&Tag&_) & (Ptr&Top&Args) &Hold&Parent&B).
intros fresh Cur;split;[intro Kind|].
2:{ split;[intro Create;contradiction|intros _].
exists s,t,child,msg;refine(conj At(conj Run(conj Eq _))).
refine(conj _(conj _(conj Top(conj _ _)))).
- unfold YF;rewrite(f_equal snd Eq:globals u=globals t);exact Act.
- unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Ptr.
- unfold transfer_arguments,Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Args.
- intros e r A R.
destruct Entry as((E&Old&_) &_).
unfold YF in A,E;rewrite E in A;injection A as<-.
rewrite Old in R;injection R as<-;refine(conj Obs(conj _(conj _ Paid))).
{ unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Parent. }
intro Op;destruct(Quiet Op)as(Q&Origin&Recipient);split;[|exact Recipient].
intros bs tx msg0 fence first owns Rt;unfold Yj;rewrite(f_equal fst Eq:memory u=memory t).
exact(Hold Q d(proj1(path_mapped _ _ _ _ M Site))Site Origin bs tx msg0 fence first owns Rt). }
rewrite(f_equal snd Eq:globals u=globals t),C in Cur;injection Cur as<-.
unfold Yj in Kind,Tag;rewrite(f_equal fst Eq:memory u=memory t),Tag in Kind;discriminate Kind.
Qed.
End QcNT.

Module Qe7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QLn QbRo QaJ Qc4 QaX Qb4 Qak QQT QN QAu.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition YiAi:list N:=YfUX++[81;86;87;243;253;32;84;93;59;63;49;71].
Definition YiAj:list N:=[60;55;57;62;94;82;83].
Definition YmX:list N:=[160;161;162;163;164].
Definition YnS:list N:=[240;241;242;244;245;250].
Definition YiAk:list N:=YiAj++YmX++[85;255]++YnS.
Definition YiAl(i:N):=negb(List.existsb(N.eqb i)YiAi).
Lemma YiAm:List.filter YiAl YfUm=
[55;57;60;62;82;83;85;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.

Lemma YiAn {F}(s y:state 64 F)j pc(op:word 8):
Yq5 s y j ->~YbS s y j ->
eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w op)) ->
w2n op<>243 ->w2n op<>253 ->w2n op<>32 ->~List.In(w2n op)[84;93;59;63;49;71] ->
List.In(w2n op)YiAk.
Proof.
intros((((Ar&Ml) &_) &_) &_)NC Pc Fetch N1 N2 NK Done.
destruct Ar as[Bad|[J Na]];[contradiction|].
destruct J as[Bad|(p&b&Pos&Get&Out&N6&N7)];[contradiction|].
rewrite Pc in Pos;injection Pos as<-;rewrite Fetch in Get;injection Get as W.
assert(E:w2n op=w2n b).
{
pose proof(w2n_lt op)as X;pose proof(w2n_lt b)as Y;change(w2n op<256)in X;change(w2n b<256)in Y.
change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;exact W. }
rewrite<-E in N6,N7.
assert(Not:~List.In(w2n op)YiAi).
{ unfold YiAi;rewrite List.in_app_iff;intros[A|[H|[H|[H|[H|[H|[H|H]]]]]]].
- apply Na;exists pc,op;auto.
- destruct Ml as[Bad|M];[contradiction|];apply M;exists pc;split;[exact Pc|rewrite Fetch,H;reflexivity].
- exact(N6(eq_sym H)).
- exact(N7(eq_sym H)).
- exact(N1(eq_sym H)).
- exact(N2(eq_sym H)).
- exact(NK(eq_sym H)).
- exact(Done H). }
assert(K:List.In(w2n op)(List.filter YiAl YfUm)).
{ apply List.filter_In;split;[rewrite E;exact(YgDO b Out)|].
unfold YiAl;apply Bool.negb_true_iff.
destruct(List.existsb _ _)eqn:B;[|reflexivity].
apply List.existsb_exists in B as(q&I&EQ);apply N.eqb_eq in EQ;subst q;contradiction. }
rewrite YiAm in K.
repeat(destruct K as[H|K];[rewrite<-H;cbn;solve[repeat(first[left;reflexivity|right])]|]).
contradiction.
Qed.
End Qe7.

Module Q7Y.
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
Import Qpm QU QaJ QbM QQ Qbm Qiu Qd8 Q8J Qkb QGL QbRF Qap Qb3 Qj8 QJ Qac Qag QT QN QG Qsu QaF Quo Q1p QL3 Qef QVg Q5v QA1 QdB Q0R QkF QbgK Qg7 Qa3 QbNG QkE Qab Qai QbT Qaa QpW QgL Qaj QY QaI Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiAo(s mid en:S)ev:
mapped s ->YF s ev ->YH ev ->
evaluate(Ytq,s)=(None,mid) ->Yl en=Yl mid ->Y7J s en ev.
Proof.
intros M A Fr Run Eq.
refine(Y93 s mid en ev _(YQJ mid en ev(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _))).
- intros key In.
refine(YbG key _(YmP key)Ytq _ s mid _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Range;refine(Y8X s mid ev None a M A _ Run).
intros i L;apply(Yi5L ev Fr a i Range);destruct L as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Theorem YiAp input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yhyl a u ev rec 71(or_introl eq_refl)Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
destruct(YfT bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(Ygn3 YA a h t ev cm target r(qbb a ev rec)
At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1 Q)))) (fun x y=>YgV a x y ev rec)_ _ I Body Good).
- intros stmt x y o fuel Check Mx(Bw&Buf)Step Flow.
exact(conj(YMp x y a ev rec stmt fuel o Check Mx Fr Gap Bw Step Flow)
(proj2(Ysl stmt x y ev rec fuel o Check Mx Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAo h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Y93 a h en ev(YQJ a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YE0 ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YBE h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfo a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YGd true en tx target).
{ destruct(Ywd bs tx msg fence first en target
(Ylm bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi3j en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeV en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
exact(Yi3f input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q).
Qed.
End Q7Y.
