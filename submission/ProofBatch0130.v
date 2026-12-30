From Candidate Require Import ProofBatch0086 ProofBatch0096 ProofBatch0105 ProofBatch0095 ProofBatch0100 ProofBatch0099 ProofBatch0090 ProofBatch0009 ProofBatch0000 ProofBatch0066 ProofBatch0035 ProofBatch0016 ProofBatch0004 ProofBatch0081 ProofBatch0054 ProofBatch0058 ProofBatch0001 ProofBatch0121 ProofBatch0082 ProofBatch0036 ProofBatch0084 ProofBatch0055 ProofBatch0023 ProofBatch0042 ProofBatch0024 ProofBatch0014 ProofBatch0047 ProofBatch0005 ProofBatch0015 ProofBatch0062 ProofBatch0059 ProofBatch0027 ProofBatch0083 ProofBatch0091 ProofBatch0106 ProofBatch0092 ProofBatch0019 ProofBatch0006 ProofBatch0022 ProofBatch0007 ProofBatch0077 ProofBatch0129 ProofBatch0127 ProofBatch0120 ProofBatch0123 ProofBatch0128 ProofBatch0003 ProofBatch0037 ProofBatch0089 ProofBatch0046 ProofBatch0018 ProofBatch0045 ProofBatch0026 ProofBatch0057 ProofBatch0124 ProofBatch0080 ProofBatch0070 ProofBatch0076 ProofBatch0093 ProofBatch0067 ProofBatch0063 ProofBatch0094 ProofBatch0088 ProofBatch0072 ProofBatch0098 ProofBatch0010 ProofBatch0075 ProofBatch0122 ProofBatch0060 ProofBatch0043 ProofBatch0079 ProofBatch0097 ProofBatch0107 ProofBatch0038 ProofBatch0039 ProofBatch0034 ProofBatch0013 ProofBatch0033 ProofBatch0074 ProofBatch0011 ProofBatch0051 ProofBatch0126 ProofBatch0030 ProofBatch0114 ProofBatch0103 ProofBatch0118 ProofBatch0087 ProofBatch0053 ProofBatch0012 ProofBatch0041 ProofBatch0073 ProofBatch0078 ProofBatch0102 ProofBatch0069 ProofBatch0068 ProofBatch0104 ProofBatch0020 ProofBatch0111 ProofBatch0052 ProofBatch0029 ProofBatch0125 ProofBatch0112 ProofBatch0044 ProofBatch0071 ProofBatch0065 ProofBatch0061 ProofBatch0056 ProofBatch0049 ProofBatch0025 ProofBatch0028 ProofBatch0064 ProofBatch0032 ProofBatch0116.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Q5H.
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
Import QjY QaEg QaLV QaIv QHw QaTg QaEI QaKg QayS Qax4 QaA9 QaFF QeD QGm QaJi QY QT Qgw Qan QaK QZ Qf7 QaE QbQ Qaj QaKk QuH QaV Qaup Qk4 QQ Qa6 QbS Qab Qai Qao QJ QaW Qac Qaa QN QdY Qa3 QG QgS.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi9D input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yjs s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
spendable t ev<=spendable h ev /\Yj t ev 32=Yj h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(YcOj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(Ybmm input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yav9 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaNw s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(YbXP h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(YfPn h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YdAE input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yvt s ev rec ->Yab s ev ->
(YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
Yj t ev 32=Yj s ev 32 /\YdV s t ev rec.
Proof.
intros D start U P Site Fetch Run Time Fields Pb.
pose proof(Ycre input ctxt s0 k s t ev rec lower D U P Site Fetch Run Time Fields Pb)as Saved.
destruct Fields as
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart).
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(Yi9D input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log)as Pay.
rename B0 into Live.
pose proof(proj1(proj1(proj1(proj1(proj2 Live)))))as St.
destruct(YaJ _ _ _(proj1 Live))as((Fr & Gap & _) & _).

split.
- refine(Yg7m 255(or_intror(or_introl eq_refl))Yz s s t ev rec St(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached Yz s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaN _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yl s)ev);rewrite <-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+ refine(proj2(YbQb 255(or_intror(or_introl eq_refl))Yz s s t ev rec(ev+n2w 32)%w St(reached_root _ _)Fetch Ms Fr Gap _ _ Run)).
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
* intros h y r Hit Eq Eval Good.
change(reached Yz s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaN _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yj y ev 32=Yj(Yl s)ev 32);rewrite <-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+ exact(proj2(proj1 Saved)).
Qed.
End Q5H.

Module Qsp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 BBPc QjY Q5F Quj Qho QeD QT QaK Qdi Qa1 Qca Qak QbQ Qc6 Qk4 QQ QaQ QbS Qcy Qbp Qab Qai QaH QcO QJ Qac Qag Q5H Qtw QxR QjU QZP Qgd Qec Qaa QN QdY Qkf QG Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.

Lemma YfPe(s t:state 64 HostMemory.HostMemory)ev rec:
Yl t=Yl s ->Yvt s ev rec ->Yvt t ev rec.
Proof.
intros Eq(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B & Loc & Init & Journal & Log & Apart).
exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b.
destruct(YfT s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
as(N & (X & Res & _) & Rest).
split;[exact(conj N(conj(conj X(conj Res(fun _ _=>eq_refl)))Rest))|].
split;[exact(YfS bs tx msg fence first s t ev Eq Loc)|].
split;[exact(Yeb s t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)|].
split;[now rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)|].
split;[exact(Ysf s t bs tx msg fence first ev Eq Log)|].
change(YSa(Yl t)ev tail);rewrite Eq;exact Apart.
Qed.

Definition Yey3(s t:state 64 HostMemory.HostMemory)j:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
List.In(w2n b)[240;241;242;244;245;250]).

Theorem Yf7r input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->
let Active:=YgT start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yac4 start head lower Inv Active Yey3 ->
Yac4 start head lower Inv Active YeyE.
Proof.
intros D start main M Sys Path U P Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=255))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(Ycf head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Root Loop)as At.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Inside:reached driver head YU(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(YajZ _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
assert(NoPrice:~Yer a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Ybik b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)Yfi)by(rewrite Code;cbn[Yfi List.In];do 19 right;left;reflexivity).
pose proof(YAn(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower(N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof(proj1(proj2(proj2 Light)))as Writes.
pose proof(Yn _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Yeom start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Fields:Yvt en ev rec).
{ apply(YfPe a en ev rec Frame).
exact(Cells ev rec Live Fr Gap). }
unfold w2w in Fe;rewrite Code in Fe.
refine(YdAE input ctxt s0 k en u ev rec lower D U P Caller Fe Call ltac:(lia)Fields _).
change(Yab(Yl en)ev);rewrite Frame;exact Buf.
Qed.
End Qsp.

Module Qa7l.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qazp QEj QcuO Qc2a Qb30 QbzZ QsI QHj QY QT Qga QZ Qap QbV QaV Qp1 QpV QaM QxX QQ QjR Qbtc QeV QWu Qaf Qao QJ Qag QkZ QN Qbh QgS QPh Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yawy(h:S)f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
YJ site f args ->reached(YdN(Yh f0))h site x ->
rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YG ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:Yawy h f0 ev rec.

Local Definition running(limit:N)(y:S):=Ylv s ev rec y /\spendable y ev<=limit.
Local Lemma moved limit y z:Yx z=Yx y ->running limit y ->running limit z.
Proof.
intros E(V & Y);split;[exact(YGW s y z ev rec E V)|].
unfold spendable,Ybh,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:middle_calls f=true ->
forall site y args b ls rt z val,YJ site f args ->
reached(YdN(Yh f0))h site y ->running limit y ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V & Y)Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank & Bf & Ga) & Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
+ split.
* split;[exact(YjI _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* exact(proj2(YazC _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+ pose proof(YbDT ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YbQc _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz & _) & Bz) & Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybh,Yj;rewrite !High by lia;exact Y].
split;[|exact(Yrs y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma YkIv target x u p:
reached(YdN(Yh f0))h p x ->
caller_path YsJ target u p x ->prefix_gas YsJ middle_calls p=true ->
Ylv s ev rec x ->Ylv s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(prefix_price_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- exact(price_step _).
Qed.

Lemma YiI6 err x u p:
reached(YdN(Yh f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free Yeu)Ybp7 p=true ->
Ylv s ev rec x ->Ylv s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(YgFf I _ _ _ Ybp7 _ _(proj1 M) (evm_free Yeu) (fun _ A=>A)p Check x u err Visit Walk
(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- intros f Name.
unfold Ybp7 in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+ exact(price_step _ f Name).
+ intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbe.arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YN _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z(Yafp(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+ exfalso;exact(Yjh(b,set_locals ls(dec_clock y))Cy(Yrw y f args b ls rt Cy Enter(YfMe f Name Other))_ _ Body val eq_refl).
Qed.
End Pricing.
End Qa7l.

Module Qa91.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qcj QT Qb8 QaK Qap QbV Qgx QbQ Qaj Qask Qte QQ QjR Qab Qai QJ Qac Qa7l Qa3j Qaa QaG QN QG QKi Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Ya7I input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
Yawy h(Yaz op)ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yi7 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y5H input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args x p ls rt val z KindW Here At Ix Enter Eval.
assert(W:Ydv YhZ f=true)by(destruct KindW as[->|[->| ->]];reflexivity).
assert(Ne:f<>strlit "extend_memory")by(destruct KindW as[->|[->| ->]];discriminate).
exact(Ybed input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At Ix Enter Eval Logic.I).
Qed.
End Qa91.

Module QbdG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcjT Qb3Z QbnC Qazp Qa8z Qb3Y QavU QcuO Qb31 QbzZ QcIQ QjN QaFA Qxl QT Qb8 Qga Qap Qbu QaE Qgx QbQ Qp1 QaM QQ Qbtc QeV Qer Qab QJ Qac Qag Qa7l QkZ QN QgS QahO QPh QRJ QQM Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YbJk(s:S)h op ev rec x:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdN body in
(op=244 \/op=250) ->Yl h=Yl s ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yawy h f0 ev rec ->
Ydp s ev ->
caller_path YsJ(request_site(YME body))x body h ->
Ylv s ev rec x /\spendable x ev+100<=spendable s ev.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target(fun p=>Yhe p ||YsJ p) []body=Some(request_site(YME body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(YgGs _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target(fun p=>YsJ p ||Yaiw p) []pre=Some(Y0z(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ P A eq_refl)as(u & Early & Rest).
assert(Pre:prefix_gas Yaiw Ydjj pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(YdMW(Yau7 ev) (Ydp9 ev) (Ydqb ev)_ _ _
(fun f=>YbKS(before_mark Yaiw pre)h ev f Mh Fr)_ _ _ _ _ Early Pre(reached_root _ _))as Kept.
destruct(Kept E)as(Eu & I).
change(spendable u ev<=spendable(Yl h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:Y1M(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target(fun p=>Y1M p ||Yaiw p) []pre=Some(Y0z(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target(fun p=>YsJ p ||Y1M p) []pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:YsJ(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ P B Off)as(v & Init & Walk).
destruct(YSF _ _ _ _ _ _ _ Init A2 eq_refl)as(w & Entry & Debit).
assert(u=w)by exact(YY8 _ _ _ _ _ _ Early Entry);subst w.
pose proof(YgGl u v ev _(path_mapped _ _ _ _ Mh Visit)Fr Eu Mark Debit)as Fee.
assert(Check:prefix_gas YsJ middle_calls(after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YbBy _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:Ylv s ev rec v).
{ apply(YGW s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
refine(Ydf5 h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YGW s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
destruct(YkIv s h f0 ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(End & J).
split;[exact End|lia].
Qed.

Lemma YeFi(s:S)h op ev rec t err:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdN body in
(op=244 \/op=250) ->Yl h=Yl s ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yawy h f0 ev rec ->
Ydp s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->YqH s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:Ylv s ev rec h).
{ apply(YGW s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,Ylv s ev rec z ->spendable z ev<=spendable h ev ->YqH s z ev rec).
{ intros z(((((Ez & Cz & Em & _) & _) & Obs) & _) & Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y1M[]pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:Yj7 YqI(effect_function Yae0 5)(YbTc f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YapP _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(Ydf4 h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(Yjy _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YbBy _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:Ylv s ev rec v).
{ apply(YGW s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
exact(Ydf5 h y s ev rec f0 Kind Mh Fr Gap Start Eval). }
destruct(YiI6 s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body(YgP7 f0 Kind)V)as(Keep & J).
change(YqH s(Yl t)ev rec);rewrite Exit;apply(Final last).
+ exact Keep.
+ transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite <-Same.
exact(Ydf4 h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End QbdG.

Module Qbe4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp Qa7a Qa7b QavU QasW QXH Qa9O QbeM QaVq QT Qb8 Qga Qap Qgx QbQ Qaj QaM QQ Qab Qai QfO QJ Qac Qa7l QbdG Qaa QN QG QgS QPh Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yknz input ctxt s0 k sys lower(s h:S)op t ret ev rec:
let f0:=Yaz op in let body:=Yh f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->
Yl h=Yl s ->evaluate(body,h)=(ret,t) ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yawy h f0 ev rec ->Ydp s ev ->
match ret with
| Some(panSem.Return _) =>YlF s t ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->YqH s t ev rec
| _ =>True
end.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Price:forall x,caller_path YsJ(request_site(YME body))x body h ->
Ylv s ev rec x /\spendable x ev+2<=spendable s ev).
{ intros x Path.
destruct(YbJk s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)as(View & Fee).
split;[exact View|lia]. }
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- refine(Ycw6 start s h t op ev rec value Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(Yn _ _ _ _ _ _ Hit Path)as At.
pose proof(Yn _ _ _ _ _ _ Sys At)as Reach.
pose proof(YvP input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(YwH _ _ _ _ At)))as Ga.
destruct(YaOe s en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)
as(u & fin & rv & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor & Fits & Below & Gas & Bank & Transfer & _ & _ & _ & Seen & Al & Paid).
change(YlF s(Yl mid)ev rec);rewrite Same.
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(Yn _ _ _ _ _ _ Sys R)as Ru.
pose proof(YaMZ input ctxt s0 k lower u D U P Ru(N.le_trans _ _ _ Time(YwH _ _ _ _ R)))as Gu.
exact(YaTT input ctxt s0 k s u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl(Transfer Quiet))Seen Al Paid).
- intros ->.
refine(YdOy start s h t op ev rec err Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _ _).
+ intros en Site.
pose proof(Yn _ _ _ _ _ _ Hit Site)as R.
exact(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys R)
(N.le_trans _ _ _ Time(YwH _ _ _ _ R))).
+ exact(YeFi s h op ev rec t err Op H Buf Arena Mx Fr Gap St W Len).
Qed.
End Qbe4.

Module QwU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QT QbQ.

Import QqP Qa68 Quy QaSD QhC Qkh Qaa3 Qnl QuH Qpb Qeu.

Import QcO Qkf Qtw Qw1 QjU QiS Qmz Qlr QkL Qot Qlc QaR QlB QiD QEj.

Import Qsp Qa91 Qbe4 Qa67 QasW QavU QvZ QpW.
Definition YdzI(s t:state 64 HostMemory.HostMemory)j:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
List.In(w2n b)[240;241;242;245]).

Theorem Yi56 input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let Active:=YgT start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yac4 start head lower Inv Active YdzI ->
Yac4 start head lower Inv Active Yey3.
Proof.
intros D start main M Sys Path TimeSys U P Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=244 \/w2n b=250))as[Kind|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
destruct(YeF x On)as(w & G & Pos & Tick).
refine(Ydgr start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch In _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
destruct(proj2(proj2(proj2 Heads))Prefix Lx en Frame)as(T & _ & _ & _ & (child & cur & aa & ak & Fr & Small & Gap & St & L) & Core & _).
pose proof(Yiw _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
assert(Ex:Yaw en ev rec)by(change(Yaw(Yl en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 en fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(YlL input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Caller Ix)as Layout.
assert(Buf:Yab en ev)by(change(Yab(Yl en)ev);now rewrite Frame).
assert(Ga:Y7 en)by(change(Y7(Yl en));now rewrite Frame).
pose proof(Ya7I input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H)as Writers.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Disp.
exact(Yknz input ctxt s0 k sys lower en h(w2n b)z r ev rec D Sys
(Yn _ _ _ _ _ _ Disp Hit)U P TimeSys Kind H Body Buf Ga(path_mapped _ _ _ _ M Caller)Fr Gap Ex Writers
ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End QwU.

Module QaZb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qazp QEj QbzZ Qa69 QcjX Qc2f QbTw QbDq QsI Qxq QHj QY QT Qga QZ Qap QbV Qbu Qij QaV QTs Qp1 QatO QpV QaM QxX QQ QjR QeV Qab QWu Q3J Qaf Qao QJ Qag QN Qbh QgS QbRC QPh Qam Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YarQ(h:S)f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->
rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YG ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:YarQ h f0 ev rec.

Local Definition running(limit:N)(y:S):=Ylv s ev rec y /\spendable y ev<=limit.
Local Lemma moved limit y z:Yx z=Yx y ->running limit y ->running limit z.
Proof.
intros E(V & Y);split;[exact(YGW s y z ev rec E V)|].
unfold spendable,Ybh,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:YbAM f=true ->
forall site y args b ls rt z val,YJ site f args ->
reached(before_mark YbU(Yh f0))h site y ->running limit y ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V & Y)Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank & Bf & Ga) & Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
+ split.
* split;[exact(YjI _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* exact(proj2(YazC _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+ pose proof(YbDT ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YbQc _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
{ assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1 Sx))as Ev.
split.
- split.
+ exact(Ybcs _ h s ev rec site args M Fr Gap Here y b ls rt _ z At(conj Bank(conj Bf Ga))Enter Body Good).
+ refine(Yrs y z ev Len _).
destruct Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 My)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K' & Fw).
unfold Yj;apply(YF7(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
- exact(N.le_trans _ _ _(YcbG y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y). }
destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz & _) & Bz) & Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybh,Yj;rewrite !High by lia;exact Y].
split;[|exact(Yrs y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma YhmF target x u p:
reached(before_mark YbU(Yh f0))h p x ->
caller_path YsJ target u p x ->value_prefix YsJ YbAM p=true ->
Ylv s ev rec x ->Ylv s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(value_prefix_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- exact(price_step _).
Qed.

Lemma YlHJ err x u p:
reached(before_mark YbU(Yh f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix(evm_free Yeu)YbAN p=true ->
Ylv s ev rec x ->Ylv s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(YgFp I _ _ _ YbAN _ _(proj1 M) (evm_free Yeu) (fun _ A=>A)p Check x u err Visit Walk
(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- intros f Name.
unfold YbAN in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+ exact(price_step _ f Name).
+ intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbe.arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YN _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z(Yafp(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+ destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter QTs.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z(YdaD(set_locals ls(dec_clock y))z _ Cy Body)D B Iy).
* exfalso;exact(Yjh(b,set_locals ls(dec_clock y))Cy(Yrw y f args b ls rt Cy Enter(YhmE f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Pricing.
End QaZb.

Module Qbj7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcjT QbnC Qazp QavU QWp QSD Qb31 QaAU QUK Qvg QcIV QcjX QbDq Qcbd Qas Qxq QjN Qxl QT Qb8 Qga Qap Qbu QaE Qgx QbQ QaD Qp1 Qkl QaM QQ QeV Qer QJ Qac Qag QN QgS QahO QRJ Qaw.
Import QaZb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjsR(s h:S)op ev rec t err:
let f0:=Yaz op in let body:=Yh f0 in let pre:=before_mark YbU body in
(op=241 \/op=242) ->Yl h=Yl s ->

Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YarQ h f0 ev rec ->
Ydp s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->YqH s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:Ylv s ev rec h).
{ apply(YGW s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,Ylv s ev rec z ->spendable z ev<=spendable h ev ->YqH s z ev rec).
{ intros z(((((Ez & Cz & Em & _) & _) & Obs) & _) & Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y1M[]pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:Yj7 YqI(effect_function Yae0 5)(YcEZ f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YapP _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(YcLa h t _ ev _(Ydd6 f0 Kind)Mh Fr E Early eq_refl).
- destruct(Yjy _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YbBy _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:Ylv s ev rec v).
{ apply(YGW s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
assert(Check:Yj7 YqI(effect_function Yae0 5)(YcEZ f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YapP _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I). }
destruct(YlHJ s h f0 ev rec Mh Fr Gap Writers err v last _
Site Body(YhmA f0 Kind)V)as(Keep & J).
change(YqH s(Yl t)ev rec);rewrite Exit;apply(Final last Keep).
transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite <-Same.
exact(YcLa h y _ ev _(Ydd6 f0 Kind)Mh Fr E Eval Logic.I).
Qed.
End Qbj7.

Module QdHs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbnC Qazp QbKa Qa8z QbrA QaHB QcuP Qc2d QbTw QbDq Qc2c QcjU Qcbd QcjV Qci Qxq QmJ QY QT Qb8 Qga Qap QaZA Qbu QaE Qgx QbQ QaM QQ Qab QJ Qac Qag QaZb QajO Qaa QN Qbh QgS QahO QPh QQM Qaw.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YjsQ(s:S) (site h:S)op ev rec target:
let body:=Yh(Yaz op)in
(op=241 \/op=242) ->YG ev ->caller_path YbU target site body h ->
Yl h=Yl s ->Yab s ev ->Y7 s ->mapped s ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->Ydp s ev ->
YarQ h(Yaz op)ev rec ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(YiK a b c d) /\
eval site YGp=Some(ValWord gas) /\
caller_path YbU target site(YK7 body)rest /\
reached body h(YK7 body)rest /\YD rest ev /\
spendable rest ev+w2n gas+100+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Gap St Len Writers.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
assert(E:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark YbU body).
set(region:=YYg(op=?242)(after_access body)).
assert(Cut:prefix_target(fun p=>YbU p ||Yaiw p) []body=Some region)
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ Path Cut eq_refl)as(entry & Early & Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(Yf2A _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark YbU region=YYg(op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a & b & c & d & Val).
assert(Ready:YD entry ev /\spendable entry ev<=spendable h ev /\
((op=?242)=false ->YbAm entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(Yfzh h entry ev _ a b c d Mh Fr E Val Access)as(A & L & T);auto.
- destruct(YdIL _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A & L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act & Initial & Prior).
pose proof(path_mapped _ _ _ _ Mh R)as M.
rename R into ToEntry.
clear Cut Early Form.
assert(Cut:prefix_target(fun p=>YbU p || YsJ p) []region=Some(Ycdv(YME body)))
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ Rest Cut eq_refl)as(x & Early & After).
pose proof(Yf2F _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark YbU region=YYg(op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target(fun p=>YsJ p || Y1M p) [] (YYg(op=?242)(after_access pre))=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:YsJ(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:Y1M(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ P B Off)as(v & R & Middle).
pose proof(YhmC _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix YsJ YbAM(after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
assert(Price:caller_path Y1M(after_access pre)v pre h).
{ refine(YgdF _ _ _ _ _ _ _ _ Access _ eq_refl R).
unfold pre,body;destruct Kind as[->| ->];reflexivity. }
assert(V:Ylv s ev rec v).
{ destruct(YfW _ _ _ _ _ Price)as(z & Exec & Eq).
apply(YGW s z v ev rec(eq_sym Eq)).
refine(YapP _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity.
- refine(YGW s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj St(fun _ _=>eq_refl))(conj Buf Arena))Len). }
destruct(YhmF s h(Yaz op)ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(L & Less).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Ex.
assert(Stable:preserves_to YsJ(strlit "value")region=true)
by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YhmG _ _ _ _(proj1 Mx)After)as(u & request & Walk & Step & Req & Keep & Same).
rewrite Value,Val in Keep.
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(YhmH u site op ev request _ target Kind Keep(path_mapped _ _ _ _ Mx Step)Fr Eu Req Walk)
as(gas & rest & Field & More & Rr & Er & Debit).
exists a,b,c,d,gas,rest;split.
{ rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val. }
refine(conj Field(conj More(conj(Yn _ _ _ _ _ _ ToEntry(Yn _ _ _ _ _ _ Visit(Yn _ _ _ _ _ _ Step Rr)))(conj Er _)))).
change(spendable entry ev<=spendable(Yl h)ev)in Initial;rewrite H in Initial.
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
eapply N.le_trans;[|exact Initial]. clear -Debit Eq Less Fee. lia.
Qed.
End QdHs.

Module QdHt.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qbe Qazp QyJ QbKb QR9 QbTe Qci Qadi Qxq QY QT Qap QaF Qak QaE Qgx QaM QQ Qab Qao QJ Qa8 Qaa QN Qbh QgS Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Lemma YkKf {F} target(o:state 64 F) (u next:state 64 F)q ev(rec:word 64):
mapped next ->YG ev ->w2n rec+104<=w2n ev ->YD next ev ->Ylv o ev rec next ->
caller_path YbU target u
(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next ->
exists x,reached(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next q x /\
caller_path YbU target u q x /\Ylv o ev rec x /\spendable x ev=spendable next ev.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YaDH,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
split;[refine(YapP YaDH st last o ev rec None _ _ Fr Gap View E Logic.I);
[vm_compute;reflexivity|exact Mnext]| destruct(YbE _ _ _ _ _ _(Ydy st _ ev 72 Ev)
(eq_refl:eval st(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))E)as(_ & _ & Keep);
unfold spendable,Ybh,Yj;rewrite !Keep by(intro Bad;apply Ydg in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity]
end.
Qed.

Definition Yg31 {F} op(h o:state 64 F)ev rec:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(Yey op)h ->sender_site site=true ->
YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Ylv o ev rec x ->Ylv o ev rec z /\spendable z ev=spendable x ev.

Lemma Yhts {F} op(h next u o:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->
Yg31 op h o ev rec ->
reached(Yh(Yaz op))h(Y2F op)next ->
Ylv o ev rec next ->caller_path YbU target u(Y2F op)next ->
Ylv o ev rec u /\spendable u ev=spendable next ev.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(YdWb op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(YkKf _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x & Site & Tail & Len & Pay).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YdV9 _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YdWa _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run Len)as(Same & Debit).
destruct(YfW _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlG _ _ _ _ At)C)).
pose proof(Ydf _(YbP 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
split;[exact(YGW o z u ev rec(eq_trans(eq_sym Data)Back)Same)|].
rewrite <-Pay,<-Debit;unfold spendable,Ybh,Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QdHt.

Module QdHu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbnC Qazp Qa8z QcuP QcjW QbDr QbTw QbDq Qci Qxq QT Qb8 Qga Qap Qbu Qgx QbQ QaM QQ Qab QaMl QJ Qac Qag QaZb QajO QN QahO QPh QQM Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjsU(s h:S)op ev rec rest:
let f0:=Yaz op in
(op=241 \/op=242) ->Yl h=Yl s ->
Yab s ev ->Y7 s ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YarQ h f0 ev rec ->
Ydp s ev ->let body:=Yh f0 in reached body h(YK7 body)rest ->
Ylv s ev rec rest.
Proof.
intros f0 Op H Buffer Arena Mh Fr Gap Stack Writers Len body R.
pose proof(Ybex op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>YbU p ||Yqw p) []body=Some(YK7 body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YevR _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark YbU body)in *.
assert(A:prefix_target(fun p=>Yqw p ||Y1M p) []pre=Some(after_access pre))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v & Price & More).
assert(B:prefix_target(fun p=>Yqw p ||YsJ p) [] (after_access pre)=Some(Ycdv(YME pre)))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ More B eq_refl)as(x & Middle & EndPath).
assert(V:Ylv s ev rec v).
{ destruct(YfW _ _ _ _ _ Price)as(z & Exec & Eq).
apply(YGW s z v ev rec(eq_sym Eq)).
refine(YapP _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- refine(YGW s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Check:value_prefix YsJ YbAM(after_access pre)=true)
by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(YhmF s h f0 ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(Vx & _).
pose proof(path_mapped _ _ _ _ Mh(cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(YfW _ _ _ _ _ EndPath)as(y & Eval & Same).
apply(YGW s y rest ev rec(eq_sym Same)).
refine(YapP _ x y s ev rec None _ Mx Fr Gap Vx Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
End QdHu.

Module QbgS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp Qbw3 QyJ QaHB QbTe QcjW Qxq QmJ Qkg QY QT Qb8 Qga QZ Qap QaZA Qgx QbQ QrS QaaC Qa0 QaM QQ Qab Qao QJ Qac QaX8 QaZb QdHs QdHt QdHu QajO Qaa QN QG Qbh QgS Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ycrf(s h start:S)op ev rec site target:
let f0:=Yaz op in let body:=Yh f0 in
(op=241 \/op=242) ->Yl h=Yl s ->
Yab s ev ->Y7 s ->mapped start ->reached QG.entry_call start body h ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YarQ h f0 ev rec ->
(forall x node args,YJ node(strlit "get_account")args ->
Y4O(Yey op)h x ev rec node(strlit "get_account")args) ->
Ydp s ev ->caller_path YbU target site body h ->
Ylv s ev rec site /\
exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(YiK a b c d) /\
eval site YGp=Some(ValWord gas) /\
spendable site ev+w2n gas+100+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
destruct(YjsQ s site h op ev rec target Op Fr Path H Buffer Arena Ms Gap Stack Len Writers)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
pose proof(YjsU s h op ev rec rest Op H Buffer Arena Mh Fr Gap Stack Writers Len R)as View.
assert(Shape:YK7 body=Seq(discard "extend_memory"[YZ8])(YbSd body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YK7 body)rest)in R.
change(caller_path YbU target site(YK7 body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y0Q _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(Ybrl start rest z s ev rec _ M0(Yn _ _ _ _ _ _ Hit Rc)
Fr Gap View Call)as(_ & Vz & Down).
assert(Sh:YbSd body=Y2F op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
enough(Yg31 op h s ev rec)as Sender.
{ destruct(Yhts op h z site s ev rec target Op Mh Fr Gap Sender At Vz Next)as(V & Same).
split;[exact V|exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]]].
rewrite Same;clear -Budget Down;lia. }
intros node x args p ls rt val fin Visit Mark Here Enter Run(((St & Obs) & B & A) & L).
destruct(Getter x node args Here x p ls rt _ fin(cut_path_reaches _ _ _ _ _ Visit)
(conj(conj St(fun _ _=>eq_refl))(conj B A))Enter Run Logic.I)as(((Sf & _) & Bf & Ga) & Keep).
split.
2:{ unfold spendable,Ybh,Yj.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
refine(conj(conj(conj Sf _)(conj Bf Ga))(Yrs x fin ev L _)).
- intros q I;rewrite <- (Obs q I);apply Keep.
destruct I as([(off & Low & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite Yq by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbgS.

Module Qbe5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp QyJ QavU QasW Q8v QaHB QaM1 Qbip Qxq QmJ QjN QY QT QU Qb8 Qga Qap QaZA Qbu Qgx QbQ QLv QFp QQu QaM QQ Qab Qao QJ Qac Qag QaX8 QaZb Qbj7 QbgS QN QG Qbh QgS Qj3 QRJ Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YeFo(s h start:S)op ev rec t r:
let f0:=Yaz op in let body:=Yh f0 in
(op=241 \/op=242) ->Yl h=Yl s ->
Yab s ev ->Y7 s ->mapped start ->reached QG.entry_call start body h ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YarQ h f0 ev rec ->
(forall x node args,YJ node(strlit "get_account")args ->
Y4O(Yey op)h x ev rec node(strlit "get_account")args) ->
Ydp s ev ->
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YT3 s t ev rec r \/
exists u target a b c d gas en mid,
caller_path YbU target u body h /\
FLOOKUP(locals u)(strlit "value")=Some(YiK a b c d) /\
eval u YGp=Some(ValWord gas) /\
reached body h Ybm en /\Yx en=Yx u /\
YDt u en /\Ya en(strlit "gas")gas /\Ylv s ev rec en /\
spendable en ev+w2n gas+100+YaER(YiK a b c d)<=spendable s ev /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid /\(exists v,r=Some(panSem.Return v)).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run Flow.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target YbU[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YQb;exact(proj1 call_cut)|exists YQc;exact(proj1 cc_cut)]. }
destruct C as(target & Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark YbU body,h)=(r,t)) \/
exists u last,caller_path YbU target u body h /\reached body h target u /\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[(ex & -> & Early)|(u & last & Path & Site & Bind)].
{ left;assert(Ms:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
exact(YjsR s h op ev rec t ex Op H Buffer Arena Ms Fr Gap Stack Writers Len Early). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(Ycrf s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)
as(View & a & b & c & d & gas & Val & Field & Budget).
destruct(Yd31 s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia)Site Bind Flow)
as[Done|(en & mid & Reach & Data & Addr & Amount & V & _ & Gen & Frame & Ret)].
- left;destruct Flow as[(v & ->)|(ex & ->)].
+ change(YlF s(Yl t)ev rec);rewrite Exit;exact Done.
+ change(YqH s(Yl t)ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
unfold spendable,Ybh,Yj;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End Qbe5.

Module QbdH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa7a Qa7b Qa1a QyJ QasW QayA QaVq QaM1 Qci QT Qb8 Qga Qap Qgx QbQ Qaj QQ QbZ Qab QaCq Qai QfO Qao QJ Qac QaX8 QaZb Qbe5 Qaa QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjsS input ctxt s0 k sys lower(s h:S)op ev rec t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
(op=241 \/op=242) ->Yl h=Yl s ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YarQ h f0 ev rec ->
(forall x node args,YJ node(strlit "get_account")args ->
Y4O(Yey op)h x ev rec node(strlit "get_account")args) ->
QaCq.paid_ready h f0 ->Ydp s ev ->let body:=Yh f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YT3 s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YeFo s h start op ev rec t r Op H Buffer Arena M(Yn _ _ _ _ _ _ Sys Handler)
Fr Gap Stack Writers Getter Len Run Flow)
as[Done|(u & target & a & b & c & d & gas & en & mid & Path & _ & _ & Hit & Data & Addr & Arg &
(((StackEn & Obs) & _ & Ga) & Align) & Credit & Body & Frame & v & ->)];[exact Done|].
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Mg).
pose proof(Y1b _ _ _ _ _ _ Exec Hit Mg(eq_trans Data(eq_sym Mg))Addr
(Ready pre u target Exec Path Mg))as Rows.
pose proof(Yn _ _ _ _ _ _ Handler Hit)as At.
destruct(YaOe s en mid ev rec gas(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))
Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)
as(u0 & fin & value & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor0 & Fits & Below & Gas & Bank & _ & Transfer & Globals & Old & Seen & Al & Paid).
pose proof(YbYr en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(Yn _ _ _ _ _ _ At Site)as Entry.
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(YwH _ _ _ _ Entry))as Bound.
pose proof(YaMZ input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(YlF s(Yl t)ev rec);rewrite Frame,Same.
exact(YaTT input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank
(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
End QbdH.

Module Qa92.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QeD Qcj QT Qax Qb8 QaK Qap QbV Qgx QbQ Qte QQ QjR Qadc Qai Qao QJ Qac Q9Z QaZb QaG QN QG Qjh Qaw.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ya1d input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
YarQ e(Yaz op)ev rec.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ
site name args x b ls rt val z W Here At Ix Enter Run.
assert(Ne:name<>strlit "extend_memory")by(destruct W as[->|[->|[->| ->]]];discriminate).
assert(Wm:Ydv YhZ name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[->|[->|[->|Al]]];try(left;reflexivity).
right;right;split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exact(YagZ x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x b ls rt _ z At Ix Enter Run Logic.I).
Qed.
End Qa92.

Module Qbbf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QapH Qkm BBCopy QavU QasW Qaw8 QeD QaM1 QdA Qkg QT Qb8 Qga QaK Qdi Qa1 Qbj Qap Qca Qak QaE Qgx QbQ Qaj QaN QNK Qc6 QbE Qa5 QQ QbZ QaQ QiT Qab Q3P QaCq QlB Qai QaH QJ QfY Qac Qgd Q9Z Qxi QbdH Qa92 Qaa QN Qk8 Qy9 QG Qay Qsc Qju QpW Qv4 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma Yj8I input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start(lower+1) ->Yp0 start(lower+1) ->YAs start(lower+1) ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->(lower+1)<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yz a ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ydp a ev ->YlF a u ev rec.
Proof.
intros D start U P AWH(_ & _ & _ & _ & _ & _ & Lookup)GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Disp Sys TimeSys Align.
pose proof(YaWT _ _(YanS _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
assert(High:lower+1<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
destruct(YaRz a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:Ycx bs tx msg fence first a ev)by exact(YfS bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(YaY a(n2w(w2n op))) ->paid_ready h(Yaz(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:(lower+1)<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(YA3 _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YWw h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YD;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKb 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Outcome:forall h z r,reached Yz a(Yh(Yaz(w2n op)))h ->
Yl h=Yl a ->evaluate(Yh(Yaz(w2n op)),h)=(r,z) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YT3 a z ev rec r).
{ intros h z r Hit H Eval Flow.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Hit))as Mhit.
refine(YjsS input ctxt s0 k sys lower a h(w2n op)ev rec z r D Sys
(Yn _ _ _ _ _ _ Disp Hit)U P TimeSys Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval Flow).
- exact(Ya1d input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YagZ o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA
(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
refine(YbBM(w2n op)Yz a a u ev rec Kind(reached_root _ _)
Fa(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End Qbbf.

Module QbiC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QzY QVd QbeF QEr Qa9I Qb9 QeH Qas Qks QY QT QU Qan QaK QQ Qai QJ Qac QIz Qaa QN Qaq QdY QG QCP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

Theorem Yf7I input ctxt s0 k d u(entry result:S)m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_start_child)entry ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->w2n YF<=w2n bs ->
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log) ->
mapped entry ->Tables entry ->Key entry ca ->
Ya entry(strlit "cm")m ->Ya entry(strlit "kind")(n2w 2) ->
Yj entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
Yp7 o ->evaluate(Yh guestFn_start_child,entry)=(o,result) ->
exists z last,Yl result=Yl last /\Y5d entry z /\YXl entry z /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z /\Key z ca /\Yb1 entry z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory entry a) /\
reached(Yh guestFn_start_child)entry YRI z /\evaluate(YRI,z)=(o,last).
Proof.
intros D start Site Route U P Run Time Floor J M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(YfKC entry result m o(proj1 M)Cm Kind Flow EntryRun)
as(z & last & _ & Cx & Init & Guard & Tail & Exit).
set(x:=set_var(strlit "csnap")(ValWord(n2w 0))entry)in *.
assert(Path:reached Yz d YfX x).
{ refine(Yn _ _ _ _ _ _ Route _).
rewrite start_child_exn_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(Kx:Ya x(strlit "kind")(n2w 2)).
{ unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
assert(Pre:evaluate(YfX,x)=(None,z)).
{ rewrite evaluate_eqn;cbn[YfX Yh guestFn_start_child body evaluate_body eval].
rewrite Kx;exact Init. }
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ x _ D Site Path(proj1 journal_globals_fixed))J).
destruct(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u x z
D U P Site Path Run Time M
(Yeb entry x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl T)
Jx Floor Cx Cell(Yb2 entry x _ _ _ _ _ _(Ya1 entry x _ _ _ _ _ eq_refl)K0)
Kx Ptr Pre)as(W & Tz & Kz & Hold & Keys & Hi).
exists z,last;refine(conj Exit(conj(YbpZ _ _ Kind Init)(conj Keys(conj Hi(conj Tz(conj Kz(conj _(conj W(conj Guard Tail))))))))).
exact(YeA entry x z _ _ _ _ _(Ya1 entry x _ _ _ _ _ eq_refl)Hold).
Qed.
End Entry.
End QbiC.

Module QbgT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QaVn QzY QEr QSX QE0 QavU QFO QeD Qb9 QeH Qas QY Qgg QT QU Qgw Qan Qga QaK QZ QbF Qap Qbg QFC QaE Qaj Qj9 QQ Qab Qai QBe QJ Qac QbiC Qaa QmP QN QdY QG Qbh QgS Qbl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

Lemma Yi4E input ctxt s0 k d u lower ev rec(a entry result:S)m sp fp sender ca bank gas o r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->YG ev ->w2n rec+104<=w2n ev ->
reached Yz d(nonce_tail false)a ->
reached(nonce_tail false)a(Yh guestFn_start_child)entry ->
evaluate(Yh guestFn_start_child,entry)=(r,result) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
Ya entry(strlit "kind")(n2w 2) ->YiE entry Yfw ->
Ya entry(strlit "out_start")(n2w 0) ->Ya entry(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->Ydp a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n YF<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
Ycv bs tx msg fence first a sender ->Yb4 a bs tx msg fence first ca ->
Ya entry(strlit "cm")m ->Ya entry(strlit "contract_address")ca ->
Ya entry(strlit "child_mark")sp ->Ya entry(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals entry=globals a |+ (strlit "scratch_ptr",ValWord m) ->
Yj entry m 16=panSem.Word sender ->Yj entry m 32=panSem.Word ca ->
Yj entry m 152=Yj a ev 168 ->Yj entry m 160=Yj a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory entry q=memory a q) ->
Yj entry m 40=panSem.Word gas ->Yj entry m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH d result ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached Yz d YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return rv),final) /\
Yl result=Yl final /\Tables z /\Key z ca /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\
Ya z(strlit "child_mark")sp /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\Yj z m 32=panSem.Word ca /\
Yj z m 16=panSem.Word sender /\Ycv bs tx msg fence first z sender /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=w2n rec /\
Yj z m 40=panSem.Word gas /\Yj z m 48=panSem.Word bank /\
YD z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Ybd z /\YdV d z ev rec /\Ydp z ev /\
spendable z ev+w2n gas+2<=spendable d ev.
Proof.
intros D start Site U P Call Cut Fr Gap Path Next Run Outcome Kind Scalars Start Size((St & Prior) & Buf)Len Credit
Floor J T KeyA Created Cm Ca Ms Fs Low Fits Room Cap Gl From To A B Outside Gas Bank.
pose proof(Yn _ _ _ _ _ _ Path Next)as Dispatch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)). pose proof(path_mapped _ _ _ _ M0 Site)as Md.
pose proof(path_mapped _ _ _ _ Md Dispatch)as Me.
pose proof(YafB a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:Yb1 a entry bs tx msg fence first).
{ intros owns R.
refine(Yiz a entry bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(Yb2 a entry bs tx msg fence first ca Pass Created)as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:Yp7 r)by(destruct Outcome as[(_ & Ret)|(ex & -> & ->)];[now left|right;exists ex;reflexivity]).
destruct(Yf7I bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u entry result m ca r lower
D Site Dispatch U P Call Cut Floor(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ a _ D Site Path(proj1 journal_globals_fixed)))J)
Me Te K Cm Kind To Ptr Rflow Run)
as(z & final & Exit & Loc & Keys & Hi & Tz & Kz & Hold & Words & Guard & Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->Yj z ev i=Yj entry ev i)by(intros;apply High;rewrite Yq by lia;lia).
pose proof(proj1 St)as(Ev & Cur & (w & Empty) & _).
assert(Active:YD z ev)by(unfold YD;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:Ybd z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:YdV d z ev rec).
{ intros q I;assert(H:w2n rec<=w2n q).
{ destruct I as([(i & Small & ->)|Big] & _);[rewrite Yq by lia|];lia. }
rewrite High by lia;rewrite Outside by(right;lia);exact(Prior q I). }
assert(SameCredit:forall i,i=32 \/i=64 \/i=192 ->Yj z ev i=Yj a ev i).
{ intros i I;rewrite Fields by lia;unfold Yj;apply Outside;right;rewrite Yq by lia;lia. }
assert(Le:Ydp z ev)by exact(Yrs a z ev Len(SameCredit 32 ltac:(auto))).
assert(Paid:spendable z ev+w2n gas+2<=spendable d ev)by(unfold spendable,Ybh;rewrite !SameCredit by auto;exact Credit).
destruct(YaAu entry z final m r(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Rflow Tail)
as[(ex & Err & Same)|(rv & dep & Ret & Cell & Depth & Open & Body)].
- left;exists ex.
destruct Outcome as[(_ & val & V)|(_ & _ & V)];[rewrite Err in V;discriminate V|].
split;[now rewrite <-V|].
change(YqH d(Yl result)ev rec);rewrite Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le(N.le_trans _ _ _(N.le_add_r _ _) (N.le_trans _ _ _(N.le_add_r _ _)Paid))))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One & _)|(ex & Err & V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(Yn _ _ _ _ _ _ Dispatch(Yn _ _ _ _ _ _ Guard Open))(conj Body(conj Exit(conj Tz(conj Kz _)))))).
destruct Loc as(Snap & Names).
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w0 & H);exists w0;unfold Ya;rewrite Names by auto;exact H. }
split;[unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold Ya;rewrite Names by(right;right;cbn[Yfw List.map List.In];auto 8);exact Start|].
split;[unfold Ya;rewrite Names by(right;right;cbn[Yfw List.map List.In];auto 8);exact Size|].
split;[unfold Ya;rewrite Names by(right;right;cbn[Yfw List.map List.In];auto 8);exact Ca|].
split;[unfold Yj;rewrite High;[exact To|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact From|rewrite Yq by lia;lia]|].
split.
{ refine(YgF entry z bs tx msg fence first sender Hold _).
exact(YgF a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold Yj;rewrite High;[exact Gas|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact Bank|rewrite Yq by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End QbgT.

Module Qbj8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa8z Qa5y QLy Q0F QaPg Qcbg Qa5I Qc2j Qa5J Qbw3 Q8v Qaxv QbKt QaFA QY Q44 Qga QZ Qap Qbu QaaC QUu QpV QaM QQ Qao QJ QaX8 Qaa QN QG Qbh QgS QQM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YdDL(start s h:S)ev rec:
mapped start ->reached QG.entry_call start(creation_body false)h ->
YG ev ->w2n rec+104<=w2n ev ->
(forall o site args,YJ site(strlit "get_account")args ->
Y4O(creation_prefix false)h o ev rec site(strlit "get_account")args) ->
Ya1V s h false ev rec.
Proof.
intros M0 At Fr Gap Getter next x Early To More View.
assert(Cut:prefix_target(fun p=>YKv p ||account_mark p) [] (creation_body false)=Some YbER)
by reflexivity.
destruct(YSF _ _ _ _ _ _ _ To Cut eq_refl)as(y & ToY & Bind).
assert(First:prefix_target(fun p=>account_mark p ||YalY p) [] (creation_body false)=Some(Y6g false))
by reflexivity.
destruct(YSF _ _ _ _ _ _ _ ToY First eq_refl)as(z & ToZ & Rest).
pose proof(YY8 _ _ _ _ _ _ ToZ Early)as ->.
destruct(Y0Q _ _ _ _ _ _ Rest eq_refl)as(mid & Extend & DecMsg).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(Ybrl start next mid s ev rec[RField 1(Var Local(strlit "x"))]M0
(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))Fr Gap View Extend)as(Mm & Vm & Paid).
destruct(YS3 _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v & ReadMsg & Last).
pose proof(YY8 _ _ _ _ _ _ Last(at_mark account_mark YbER(set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(Ya8q YKv(YS2 false)x y(strlit "a")One(strlit "get_account")[YRW](YS2 false)eq_refl Bind)
as(p & ls & rt & val & out & Entry & Run & Final & _).
pose proof(YY8 _ _ _ _ _ _ Final(at_mark YKv(YS2 false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(YfJW _ _ _ _ ToY eq_refl eq_refl)as Pick.
assert(Ix:rjbL y ev rec y).
{ rewrite Eq;destruct Vm as(((St & _) & Bf & Ga) & _).
exact(conj(conj St(fun _ _=>eq_refl))(conj Bf Ga)). }
destruct(Getter y(before_mark YiY YbER) [YRW] (conj eq_refl eq_refl)
y p ls rt _ out(cut_path_reaches _ _ _ _ _ Pick)Ix Entry Run Logic.I)as(LiveOut & Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->Yj x ev i=Yj mid ev i).
{ intros i Bound;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qbh.Ybh;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St & Obs) & Bf & Ga) & Len).
refine(conj(conj(conj _ _)_)(Yrs mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj1 LiveOut)).
- intros q W;rewrite <-(Obs q W);apply High;destruct W as[[(i & I & ->)|Hi]_];[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Qbj8.

Module QdHv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5y Qaxv Qlb Qax Qan QaK Qcu QbO Qct QfC Qf1 Qao QJ QaS QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example address_floor_checked:
YjK[]Yz=true /\YhO Yz=true /\
excludes_site YlV Yl9 Yz=true /\
List.forallb(YaE YKv writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YkrH {F}(d x:state 64 F)second:
code d=Yi ->YaG(w2n YF)(globals d) ->
reached Yz d(YS2 second)x ->
forall hp,Yo x hp ->w2n YF<=w2n hp.
Proof.
intros Code Alloc Site hp Ptr.
destruct address_floor_checked as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached Yz d q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Mark:YKv(YS2 second)=true)by(destruct second;reflexivity).
destruct(Ym0 Yz d _ Code NoReset YKv Table Marks Pure Alloc _ _ Site Mark)
as(h & H & Bound & _).
unfold Yo in Ptr;rewrite Ptr in H;injection H as <-;exact Bound.
Qed.
End QdHv.

Module Qbj9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qazp Qa8z Qa5y QLy Q0F Qc2n Qcbg Qa5I Qa5J Qaxv QVK QaFA Qah Qgw Qb8 Qan Qga QaK Qap QbY QUu QaM QQ Qab QJ Qac QdHv QaS Qaa Qjr QN QG QgS QQM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Theorem YdDM(start s d h u next pre:S)second ev rec:
mapped start ->reached QG.entry_call start(creation_body second)h ->
Scratch h ->code d=Yi ->YaG(w2n YF)(globals d) ->
reached Yz d(creation_body second)h ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
caller_path YiY(YBE second)u(creation_body second)h ->
caller_path YalY(Y6g second)next(creation_body second)h ->
Ylv s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->

Ya1V s h second ev rec ->
YdV s pre ev rec /\Ydp pre ev /\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Code Alloc Inside Fr Gap Stack Path Early View Exec Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target(fun p=>YiY p ||YKv p) [] (creation_body second)=Some(YS2 second))
by(destruct second;reflexivity).
destruct(YSF _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x & To & Rest).
assert(Cut2:prefix_target(fun p=>YKv p ||YalY p) [] (creation_body second)=Some(Y6g second))
by(destruct second;reflexivity).
destruct(YSF _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y & To2 & More).
pose proof(YY8 _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).

{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")YRw(creation_body second)=true /\
keeps_key(strlit "keccak_pad")YRw(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yam _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(Yam _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold YbY;rewrite A,B;exact ScratchH. }

pose proof(YkrH d x second Code Alloc(Yn _ _ _ _ _ _ Inside Site))as Low.
destruct(YfJs s x u second ev rec(path_mapped _ _ _ _ Mh Site)Fr Gap Vx Layout Low Rest)
as((((_ & Obs) & _) & Al) & Cost).
destruct(Yz9 _ _ _ _ _ Path)as(z & Normal & End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
change(YdV s(Yl pre)ev rec /\Ydp(Yl pre)ev /\
spendable(Yl pre)ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End Qbj9.

Module QbdI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qazp QLy Q0F Qa5I QbgA QEr Qa5J QaM1 QVK QT Q7p QaRj Qke QaKl Qau Qgw Qb8 Qan Qga QaK Qap QaE Qaj QawO QbY QUu QaM QQ Qab Qai QJ Qac Qbj8 Qbj9 QaX8 QaS Qaa QN QG QgS.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ycj4(s h t:S)second ev rec r:=
forall pre u ls rt mid,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid t r ->
YdV s pre ev rec ->Ydp pre ev ->spendable pre ev+2<=spendable s ev ->
YT3 s t ev rec r.

Theorem YcV9 input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,d)=(None,result) ->lower<=clock result ->
YaG(w2n YF)(globals d) ->
Yaw s ev rec ->Yp7 r ->
YG ev ->w2n rec+104<=w2n ev ->Ylv s ev rec s ->
(second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->
Ycj4 s h t second ev rec r ->
evaluate(creation_body second,h)=(r,t) ->YT3 s t ev rec r.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Dispatch Via))as M.
destruct(YO0 h t second r M Fl Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & _ & Path & Entry & At & Out)].
- destruct Fl as[(v & ->)|(e & ->)].
+ assert(Cut:prefix_target YiY[] (creation_body second)=Some(YBE second))
by(destruct second;[exact create2_cut|exact Yau3]).
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x & last & Path & _).
destruct(Yz9 _ _ _ _ _ Path)as(z & Normal & _).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+ assert(Ms:mapped s)by(change(mapped(Yl s));rewrite <-E;exact M).
exact(YfJR s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(Yz9 _ _ _ _ _ Path)as(z & Normal & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
assert(Act:YD h ev)by(change(YD(Yl h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next & AfterCharge & Early & Visit & V & Pay).
pose proof(YcM1 s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M0 Base ltac:(vm_compute;reflexivity)
Dispatch)as Scratch.
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(Yn _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:Ya1V s h second ev rec).
{ destruct second;[exact(YcML start s h ev rec M0 AtH Fr Gap)|].
refine(YdDL start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(Yc36 input ctxt s0 k lower d result h o ev rec YiY(Yh guestFn_op_create)
node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix & (Idx & Target) & _).
exact(Yaje start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret
(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(YdDM start s d h u next pre second ev rec M0 AtH ScratchH
(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen & Len & Cost).
change(spendable next ev+12000<=spendable(Yl h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(Tail pre u ls rt mid Exec Eq Path Entry At Out Seen Len Budget).
Qed.
End QbdI.

Module Qa7m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QapH Qmp Qkm BBCopy QLy QhC QEr QavU QasW QeD QaM1 QdA QT QU Qke Q7d Qb8 QmD Qan Qga QaK Qdi Qa1 Qbj Qap Qca Qak Qgx QbQ Qaj QaN Qc6 QuH Qaup QvG QpV QbE Qa5 QQ QaQ QiT Qab Qai QaH QJ Qac Qag QbdI QaNA QaCR QaS QN Qy9 QG Qay Qv7 Qa15 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yckd(a:S)op ev rec:=
forall d e t r,op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->Yl e=Yl a ->
evaluate(Ye1 d,e)=(r,t) ->Yp7 r ->
forall bs tx msg fence first,
(forall pre,evaluate(creation_prefix d,e)=(None,pre) ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) ->
Ycj4 a e t d ev rec r.

Lemma YgCm input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start(lower+1) ->YzN start(lower+1) ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->(lower+1)<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->
Ydp a ev ->Yckd a(w2n op)ev rec ->YlF a u ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Journal & Fields & Links).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(YaUl a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaG(w2n YF)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:Ycx bs tx msg fence first a ev)by exact(YfS bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Outcome:forall e t r,reached Yz a(Yh(Yaz(w2n op)))e ->
Yl e=Yl a ->evaluate(Yh(Yaz(w2n op)),e)=(r,t) ->
Yp7 r ->YT3 a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yaz(w2n op))=Ye1 d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(Yad1 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix & Sender).
refine(YcV9 input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder
D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)
_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(YbBM(w2n op)Yz a a u ev rec Kind(reached_root _ _)
Fetch(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End Qa7m.

Module QbiD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaPZ QeD Qb9 QY QT QU Qke Q7d Qbcr Qeq Qgw QpG Qb8 QaK QZ QvG QbZ QFb Q3P QXQ Q8P Qai QJ Qaa QN QkW QG Qbh QgS Qa7.
Import Qsb Qj9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Theorem Ygim input ctxt s0 k lower(a u h x:S)ev rec bs tx msg fence first ls z val addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YIz a h ev bs tx msg fence first ->Yaw h ev rec ->w2n rec+104<=w2n ev ->
Yab h ev ->YHA h x ev ->
let g:=set_locals ls(dec_clock x)in
reached Yby h(Yh guestFn_get_account)g ->
Ya g(strlit "addr")addr ->Ycv bs tx msg fence first h addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
qbb h ev rec post /\YdV h post ev rec /\Yj post ev 32=Yj h ev 32 /\
spendable post ev=spendable h ev.
Proof.
intros Decl start U P Site Rd DRun Cut
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & Journal)
Stack Gap Buf Clear g Child Addr Key0 Body post.
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
pose proof(Yfh x g _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ig.
assert(Kg:Ycv bs tx msg fence first g addr).
{ refine(Yk7 bs tx msg fence first x g addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x g bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
assert(Phase:YFw true g tx addr).
{ destruct(YvE bs tx msg fence first g addr Kg(proj2(proj2 Ig)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL g bs tx addr(proj2(proj2 Ig))(YazL g bs pl rows n bo arr tx log builder msg fence first addr Ig Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ig)))High).
- right;exact Res. }

destruct(YeK h ev rec Stack)as(cur & Cur & Lower & Upper).
assert(Sg:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord cur)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord cur));now rewrite(proj1 Clear). }
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros q I.
exact(YHS input ctxt s0 k g z val q cur lower bs pl rows n bo arr tx log builder msg fence first
Decl(Yn _ _ _ _ _ _ Site Hit) (proj1 Ig)addr Phase Addr Sg ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->
memory post q=memory h q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Clear))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
{ assert(Bx:qbb h ev rec x).
{ refine(YcwU h x h ev rec Fr Gap(proj1 Clear)_(conj(conj Stack(fun _ _=>eq_refl))Buf)).
intros q Q;apply(proj2(proj2(proj2 Clear)));intros i I Same;subst q.
destruct Q as[Lo|[Hi|(j & J & Eq)]].
- cbn in I;rewrite Yq in Lo by lia;lia.
- cbn in I;rewrite Yq in Hi by lia;lia.
- apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I,J;lia. }
exact(YoF h z post ev rec eq_refl
(Ya7T input ctxt s0 k g z h ev rec val cur lower bs pl rows n bo arr tx log builder msg fence first
Decl(Yn _ _ _ _ _ _ Site Hit)U P Body ltac:(lia)Fr Gap(proj1 Ig)addr Phase Addr Sg Lower Upper
(YoF h x g ev rec eq_refl Bx))). }
split.
- intros q(See & _);apply Watch.
+ destruct See as[(i & I & ->)|Hi];[rewrite Yq by lia|];lia.
+ intros i I;apply YSA;[exact(Y8i ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj h ev i).
{ intros i I;apply Watch;[rewrite Yq by lia;lia|].
intros j J Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
split;[apply W;auto|unfold spendable,Ybh;rewrite !W by auto;reflexivity].
Qed.
End QbiD.

Module Qa4D.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QZi QaJh QaPZ QaPg QhC Qa3a QEr Qbgz QavU QasW QaE6 QeD QaM1 QY QT QU Qke Q7d Qgw Qb8 QmD Qga QaK Qaj QaM QQ Qab Qai QJ Qac Qa7m QbiD Qaa QN QG QgS.
Import Qbgy QaVk QbQ Qj9.
Import Qsb Qa3i QacO.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfoS(a:S)ev rec :=
forall w last o,
reached Yz a Ygs w ->mapped w ->
YamA w ev ->Ya3q a w ev ->
qbb a ev rec w ->Ydp w ev ->spendable w ev+2<=spendable a ev ->
Yp7 o ->evaluate(Ygs,w)=(o,last) ->
YNT w last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a last ev rec).

Lemma Ycrd input ctxt s0 k lower(a result:S)op ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,result) ->lower<=clock result ->
w2n rec+104<=w2n ev ->YfoS a ev rec ->Yckd a op ev rec.
Proof.
intros D start U P Site DRun Low Gap Callback second h t r Kind Via E Run0 Fl bs tx msg fence first Prefix Sender
pre u ls rt mid en Exec Eq Origin Entry At Out Prior Len Budget.
destruct(Sender en At)as(Named & ca & LocalKey & KeyCa & Link).
pose proof Named as(pl & rows & n & bo & arr & log & builder & sp & Fr & A & Empty & Idx & Target & _).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
pose proof(proj1(proj1(proj1(Prefix pre Exec))))as Stack.
pose proof(proj1 Stack)as(Ev & Cur & Emp & _).
assert(StackEn:Yaw en ev rec)by(change(Yaw(Yl en)ev rec);rewrite <-Eq;exact Stack).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Via At)as Rd.
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- pose proof(eq_trans(eq_trans(Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R: r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e & -> & Err & _)|(v & w & Ok & _)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(YqH a(Yl t)ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _(N.le_add_r _ _)Budget).
- destruct(YaDv en mid ev msg bs tx fence first o Me Fr A Empty Target ltac:(lia)Flow Run)
as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & Arg & (Key & _) & Read & Post & Tail & Exit).
assert(Buf:Yab en ev).
{ change(Yab(Yl en)ev);rewrite <-Eq;exact(proj1(proj2(proj1(Prefix pre Exec)))). }
destruct(Ygim input ctxt s0 k lower a result en x ev rec bs tx msg fence first ls' z val addr
D U P Site Rd DRun Low Named StackEn Gap Buf Clear Visit Arg Key Read)as(Banks & Obs & Size & Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in *.
assert(Seen:YdV a post ev rec).
{ intros q I;rewrite(Obs q I),<-(f_equal memory Eq:memory pre=memory en);exact(Prior q I). }
assert(AlignPost:Ydp post ev).
{ refine(Yrs pre post ev Len(eq_trans Size _));unfold Yj;now rewrite(f_equal memory Eq:memory pre=memory en). }
assert(Credit:spendable post ev+2<=spendable a ev).
{ rewrite Debit;change(spendable(Yl en)ev+2<=spendable a ev);rewrite <-Eq;exact Budget. }
assert(Result:YNT post last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a last ev rec)).
{ destruct(YeBG post last ev rec o(path_mapped _ _ _ _ Me Post)Fr Gap
(proj1(proj1 Banks))Flow Tail)as[Reject|Warm];[now left|].
destruct Warm as(w & fin & VisitW & Fw & _ & RunW & Fend).
pose proof(Yn _ _ _ _ _ _ Post VisitW)as PathW.
destruct(Ycph input ctxt s0 k lower a result en w ev bs tx msg fence first
D U P Site Rd DRun Low Me Named PathW)as(Row & Index).
assert(Q:qbb a ev rec post)by exact(conj(conj(proj1(proj1 Banks))Seen)(proj2 Banks)).
assert(Lw:Ydp w ev)by(change(Ydp(Yl w)ev);rewrite Fw;exact AlignPost).
assert(Cw:spendable w ev+2<=spendable a ev)by(change(spendable(Yl w)ev+2<=spendable a ev);rewrite Fw;exact Credit).
pose proof(Callback w fin o(Yn _ _ _ _ _ _ Rd PathW) (path_mapped _ _ _ _ Me PathW)
Row(Index ca LocalKey KeyCa Link) (YgC a post w ev rec Fw Q)Lw Cw Flow RunW)as Paid.
change(YNT(Yl w) (Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a(Yl fin)ev rec))in Paid.
rewrite Fw,<-Fend in Paid;exact Paid. }
destruct Out as[(ex & -> & Err & Back)|(v & w & Return & Started & Back)].
+ rewrite Body in Err;injection Err as ->.
change(YT3 a(Yl t)ev rec(Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0 & _ & Fault)|(Bad & _)]];[|exact Fault|discriminate Bad].
exact(YdpX a post last ev rec _ Flow Seen AlignPost ltac:(clear -Credit;lia)Reject).
+ rewrite Body in Return;injection Return as ->.
change(YT3 a(Yl t)ev rec r);rewrite Back.
refine(YelT a post last u mid w ev rec v r(YP _ _ _ _ Body Me)Fr Gap Fl Seen AlignPost ltac:(clear -Credit;lia)Exit Started _).
destruct Result as[Reject|[(ex & Bad & _)|(Ok & Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right. }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qa4D.

Module QbgU.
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
Import Qa8H Qbe QT QU Qap QFC Qaj QaiY Qj9 Qsb QQ QbZ Qbp Qab QXQ Qai QJ Qaa QUA QaG QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Yfpd input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YFw true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YPP en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(YbHt x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YcxG input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Y3F en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|exact High].
exact(YoF o last _ ev rec eq_refl(YBb o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
End QbgU.

Module Qa4E.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QXp QUL Qa3a QEr QavU QasW QY Qa3i QaX5 QaiJ QacO Qga QaK QZ QaiY QBF Qj9 Qsb QsK QQ QeV Qbq QJ Qac Qa4D QxQ QN QkW Qar Qbh QgS Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YijL(a w t:S)ev rec:
mapped w ->w2n rec+104<=w2n ev ->YamA w ev ->Ya3q a w ev ->
qbb a ev rec w ->evaluate(QUL.Ys4,w)=(None,t) ->
Yaaa a t /\qbb a ev rec t /\Yj t ev 32=Yj w ev 32 /\spendable t ev=spendable w ev.
Proof.
intros M Gap(hp & row & Cell & Ready & Hp & Lim)Index Q Warm.
split;[exact(YbA5 a w t ev M Index Warm)|].
destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & Fr & Ev & _ & _ & K & _).
destruct(Y92 w t ev(Yv row)ca M K Ev
(conj(Yca w ev 168 M Fr ltac:(lia)eq_refl)Cell)Warm)
as(en & fin & rv & Entry & Exit & _ & Tab & Key & Value & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hpe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
pose proof(YJ9 en fin hp row ca(n2w 1)rv(YGK w en hp row Entry Ready)
Hpe Lim Me Tab Key Value Body)as High.
destruct(YeK w ev rec(proj1(proj1 Q)))as(sp & _ & Low & HighSp).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
split.
- pose proof(YgC a w en ev rec Entry Q)as(B & P).
exact(YgC a fin t ev rec Exit(YBb a en fin ev rec Fr Gap
(YUD en fin _(proj1 Me)Body)(fun q I=>High q ltac:(lia))B P)).
- assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj w ev i).
{ intros i I;unfold Yj;rewrite(f_equal memory Exit:memory t=memory fin),<-(f_equal memory Entry:memory en=memory w).
apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|unfold spendable,Ybh;rewrite !Keep by auto;reflexivity].
Qed.

Definition Yfo0(a:S)ev rec :=
forall t last o,
reached Yz a Y9J t ->mapped t ->Yaaa a t ->
qbb a ev rec t ->Ydp t ev ->spendable t ev+2<=spendable a ev ->
Yp7 o ->evaluate(Y9J,t)=(o,last) ->
YNT t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a last ev rec).

Lemma Yckk(a:S)ev rec:
w2n rec+104<=w2n ev ->Yfo0 a ev rec ->YfoS a ev rec.
Proof.
intros Gap Next u last o At Mu Row Index Q Len Credit Flow Run.
rewrite Y9y in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w & Warm & Tail)|(_ & Bad)].
2:{ exfalso;pose proof Bad as B.
unfold QUL.Ys4 in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(Yjh(QUL.Ys4,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(YijL a u w ev rec Mu Gap Row Index Q Warm)as(Deploy & Banks & Size & Debit).
rewrite Y9y in At.
destruct(Next w last o(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm))
(YP _ _ _ _ Warm Mu)Deploy Banks(Yrs u w ev Len Size)
ltac:(rewrite Debit;exact Credit)Flow Tail)as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End Qa4E.

Module Qa7n.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbL QaKI QUL QhC Qa3a QEr QavU QasW QY QT Qa9W QaX5 Qga QaK QZ Qap Qj9 Qsb QvG QQ QbZ QXQ Qai QJ Qac QbgU Qa4E Qaa QN QkW QG Qbh QgS.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yfoi(a:S)ev rec :=
forall t last o,
reached Yz a YRv t ->mapped t ->Yaaa a t ->
qbb a ev rec t ->Ydp t ev ->spendable t ev+2<=spendable a ev ->
Yp7 o ->evaluate(YRv,t)=(o,last) ->
YNT t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a last ev rec).

Lemma Yckg input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->Yfoi a ev rec ->Yfo0 a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last o At M Index Q Len Credit Flow Run.
rewrite Yae2 in At,Run.
destruct(Yb7s t last(strlit "alive")One(strlit "is_account_alive")QUL.Ynr
YRv o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)
as(b & ls & rt & z & val & fin & Entry & Body & Shape & Ty & Tail & Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Ydhy input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia))as Post.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fc & Ev & Sp & Lo & Rest).
destruct Entry as(vs & Args & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock t))in *.
set(post:=set_var(strlit "alive")val(set_locals(locals t)z))in *.
destruct(YeK t ev rec(proj1(proj1 Q)))as(cur & Cur & _ & Upper).
rewrite Sp in Cur;injection Cur as <-.
pose proof(proj1(YkJ t bs tx msg fence first ca Created(proj2(proj2 Ix))))as Res.
destruct(Yfpd input ctxt s0 k en z a ev rec val sp lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Body ltac:(lia)Fr Gap(proj1(Yfh t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))
ca(readable_frame true t en tx ca eq_refl(or_intror Res))Addr Sp Lo Upper(YoF a t en ev rec eq_refl Q))as(Bz & High).
pose proof(YoF a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybh;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin o Path(YP _ _ _ _ Body M)Post Banks
(Yrs t post ev Len(Keep 32 ltac:(auto)))ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YNT post(Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a(Yl fin)ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End Qa7n.

Module Qa5X.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QXp QUL Qa3a QEr QavU QasW QY Qa3i QaX5 QaiJ QacO Qga QaK QZ QaiY QBF Qj9 Qsb QsK QQ QeV Qbq QJ Qac Qa4D QxQ QN QkW Qar Qbh QgS Qad Qae.
Import QbgU Qa4E Qa9W QaKI QbL QhC QXQ QvG QbZ QG Qai Qaa QT Qap Qam Qbp QU.
Import Qa7n Qbgs QPY Qab QRK QWz QpV Qet Qa7 Qgw.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma YcjZ(a t w:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->gas_step t w ev ->qbb a ev rec t ->
qbb a ev rec w /\Yj w ev 32=Yj t ev 32.
Proof.
intros Fr Gap(G & _ & _ & W) (B & P).
assert(K:forall i,i<=40 ->Yj w ev i=Yj t ev i).
{ intros i Bound;apply W;intros j J Eq;apply Ydg in Eq;
change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
refine(conj(conj(Yawz t w a ev rec Fr Gap G _ B)
(Yio t w ev _ _ P))(K 32 ltac:(lia))).
- intros q Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto.
- now rewrite G.
- intros i I;apply K;destruct I as[->|[->| ->]];lia.
Qed.

Definition YfNX(a:S)ev rec :=
forall w last gas o,
reached Yz a YFg w ->mapped w ->Yaaa a w ->
qbb a ev rec w ->Ydp w ev ->Ya w(strlit "create_gas")gas ->
spendable w ev+w2n gas+2<=spendable a ev ->
Yp7 o ->evaluate(YFg,w)=(o,last) ->
YNT w last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a last ev rec).

Lemma Ycki(a:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->YfNX a ev rec ->Yfoi a ev rec.
Proof.
intros Fr Gap Next t last o At M Index Q Len Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
destruct(Yek1 t last ev o M Fr Act Flow Run)as[(Step & Loss)|(w & fin & gas & Visit & Step & Names & Arg & Bound & Tail & Exit)].
- destruct(YcjZ a t last ev rec Fr Gap Step Q)as(((Stack & Obs) & _) & Size).
left;refine(conj(conj Stack _)(conj Size Loss)).
intros q I;rewrite(Obs q I);symmetry;exact(proj2(proj1 Q)q I).
- destruct(YcjZ a t w ev rec Fr Gap Step Q)as(Banks & Size).
pose proof(Next w fin gas o(Yn _ _ _ _ _ _ At Visit)(path_mapped _ _ _ _ M Visit)
(Ydxm a t w ev Index Act Step Names)Banks(Yrs t w ev Len Size)Arg ltac:(lia)Flow Tail)as Paid.
change(YNT w(Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a(Yl fin)ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
+ intros q I;rewrite(Obs q I:memory last q=memory w q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
+ change(spendable last ev<=spendable w ev)in Loss;lia.
Qed.
End Qa5X.

Module Qa7o.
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
Import Qa07 Qcaw Qbdv Qaqv Qaia QT QU QaRi Qcb5 QbuC Qap Qaj Qj9 Qsb QQ QbZ Qab QXQ Qai Qaf QJ QfY Qac Qe4 Qnu Qaa QaG QN QkW Ql2 QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem Yiqy input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YG ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
qbb o ev rec s ->forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ intros addr _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycd s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(YaiP x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(YgC o s x ev rec Ex I)as Ix.
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Sp & Floor & Cap).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YbpR input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name Ywm ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Ywm;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
intros addr Hi.
rewrite(f_equal memory Et:memory t=memory b),<-(f_equal memory Ex:memory x=memory s).
transitivity(memory a addr).
- refine(Yc64 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
- rewrite(f_equal memory Ea:memory a=memory y).
apply(YazT x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia.
Qed.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YfN0 input ctxt s0 k(en z o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Sponge & RM & Tk & Bk & Addr)I.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycd en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(Ynf en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Ye0s input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(Ynf en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeK en ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
pose proof(Ya7T input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YgC o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
intros addr Hi;rewrite(f_equal memory Frame:memory z=memory last).
transitivity(memory x addr).
2:{ exact(YHS input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
pose proof(Ya4 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(Yiqy input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key
(Ycd mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YgC o mid x ev rec eq_refl Im)addr Hi).
Qed.
End Qa7o.

Module Qa7p.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbL QUL QhC Qa3a QzY QEr QRK QavU QasW Qb9 QeH QY QT QU Qke QaRi QaX5 QU1 Qa9X Qga QaK QZ Qap Qj9 Qsb QvG QQ QbZ Qai QJ Qac Qa5X Qa7o Qaa QN QG Qbh QgS.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfFr(a:S)ev rec :=
forall t last gas o,
reached Yz a gc_t2 t ->mapped t ->(exists child,YbcW t child) ->
qbb a ev rec t ->Ydp t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->
Yp7 o ->evaluate(gc_t2,t)=(o,last) ->
YNT t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a last ev rec).

Lemma Yckh input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YfFr a ev rec ->YfNX a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M Index Q Len Arg Credit Flow Run.
unfold YFg in At,Run.
destruct(Yb7s t last(strlit "deployable")One(strlit "account_deployable")QUL.Ynr
gc_t2 o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)
as(b & ls & rt & z & val & fin & Entry & Body & Shape & Ty & Tail & Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
pose proof(YenH input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia)
(dispatch_journal input ctxt s0 k a _ _ _ D Site Path(proj1 journal_globals_fixed)))as Post.
destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fc & Ev & Sp & Lo & Rest).
destruct Entry as(vs & Args & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock t))in *.
set(post:=set_var(strlit "deployable")val(set_locals(locals t)z))in *.
assert(Seed:deploy_seed en).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
pose proof(Yfh t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
assert(Ce:Yb4 en bs tx msg fence first ca)by exact(Yb2 t en bs tx msg fence first ca
(Ya1 t en _ _ _ _ _ eq_refl)Created).
destruct(YkJ en bs tx msg fence first ca Ce(proj2(proj2 Ie)))as(Tk & Bk).
exact(conj Floor(conj(proj1 Ie)(conj Tk(conj Bk Addr)))). }
pose proof(YoF a t en ev rec eq_refl Q)as Qe.
pose proof(Ydrp input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as Bz.
pose proof(YfN0 input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as High.
assert(ArgPost:Ya post(strlit "create_gas")gas).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg. }
pose proof(YoF a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybh;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin gas o Path(YP _ _ _ _ Body M)Post Banks
(Yrs t post ev Len(Keep 32 ltac:(auto)))ArgPost ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YNT post(Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a(Yl fin)ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End Qa7p.

Module Qa7q.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QaUD QhC Qbgt Qa3a QzY QEr Qbgu QE0 QavU QasW QFO QeD Qb9 QeH QY QU QU1 QQC QMa QKT QUV Qga QaK QZ Qap QaE QaiY Qj9 Qsb QQ QbZ Qab Qai QJ Qac Qa7p Qa5X Qaa QN QkW QG Qbh QgS.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfoJ(a:S)ev rec :=
forall t last gas o,
reached Yz a(nonce_tail false)t ->mapped t ->YbcW t ev ->
qbb a ev rec t ->Ydp t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->
Yp7 o ->evaluate((nonce_tail false),t)=(o,last) ->
YNT t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a last ev rec).

Lemma Yckj input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YfoJ a ev rec ->YfFr a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M(child & Index)Q Len Arg Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
assert(EvEq:child=ev).
{ destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & _ & A & _).
unfold YD in A,Act;rewrite Act in A;now injection A. }
subst child.
destruct(YeLz t last ev o M Act Flow Run)as(hit & x & stop & To & Step & Names & Gas & Debit & Arm & Exit).
destruct(YcjZ a t x ev rec Fr Gap Step Q)as(Qx & Lx).
destruct(Ydod t x ev Index Step Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
_ & Ax & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M To)as Mx.
destruct(YawX x stop hit sender o Mx Addr Flow Arm)as(en & fin & rv & after & SiteN & Init & KeyN & Nonce & Out & Loc & Path & Tail).
pose proof(Yn _ _ _ _ _ _ At To)as Rd.
pose proof(Yn _ _ _ _ _ _ Rd SiteN)as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ync x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx SiteN)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb2 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
pose proof(YgC a x en ev rec Init Qx)as Qe.
destruct(YeK en ev rec(proj1(proj1 Qe)))as(sp & Sp & Lower & Upper).
destruct(YbsP input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Me Te KeyN Read Je Sp Floor Nonce ltac:(lia))as(_ & High).
pose proof(YgC a fin after ev rec Out
(YBb a en fin ev rec Fr Gap(YaPF en fin sp rv Me Sp Nonce)
(fun q H=>High q ltac:(lia)ltac:(lia))(proj1 Qe)(proj2 Qe)))as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj after ev i=Yj x ev i).
{ intros i I;unfold Yj;rewrite(f_equal memory Out:memory after=memory fin),<-(f_equal memory Init:memory en=memory x).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Size:Yj after ev 32=Yj t ev 32)by exact(eq_trans(Keep 32 ltac:(auto))Lx).
assert(Budget:spendable after ev=spendable t ev).
{ rewrite <-Debit;unfold spendable,Ybh;rewrite !Keep by auto;reflexivity. }
pose proof(path_mapped _ _ _ _ Mx Path)as Ma.
pose proof(Yn _ _ _ _ _ _ Rd Path)as After.
enough(YNT after stop ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a stop ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a stop ev rec))as Paid.
{ change(YNT after(Yl stop)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH a(Yl stop)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF a(Yl stop)ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I:memory last q=memory after q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Budget in Loss. }
destruct hit.
- left;pose proof(proj1(proj1 Banks))as St.
exact(conj(proj1(Ya24 after stop ev rec o Ma Fr Gap St Flow Tail))
(YeiO after stop ev rec o Ma Fr Gap St Flow Tail)).
- refine(Next after stop gas o After Ma _ Banks(Yrs t after ev Len Size)_ ltac:(rewrite Budget;exact Credit)Flow Tail).
2:{ unfold Ya;rewrite Loc,Gas;exact Arg. }
destruct(YbIh input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Me Te KeyN Read Je Floor Nonce ltac:(lia))as(Tf & Pres).
destruct(Ync fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb2 en fin _ _ _ _ _ _ Pres Ke))as(Ta & Ka).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj(proj1(proj1(proj1(proj1 Banks))))(conj Ta(conj _(conj _(conj _(conj Floor(conj _ Ka)))))))).
+ unfold Ya;rewrite Loc;exact Addr.
+ exact(YgF en after bs tx msg fence first sender
(YeA en fin after _ _ _ _ _ Pres(Ya1 fin after _ _ _ _ _ Out))Read).
+ rewrite(dispatch_journal input ctxt s0 k a _ after _ D Site After(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k a _ en _ D Site Visit(proj1 journal_globals_fixed));exact Je.
+ unfold Ya;rewrite Loc;exact Ca.
Qed.
End Qa7q.

Module Qa7r.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QaHA QbeN QavU QasW QFO QeD QY Qgg QT QU Qan Qga QaK Qj9 Qab QJ Qac Qa7q Qaa QN QkW QdY QgS.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfDk(d:S)ev rec :=
forall(a site final:S)m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first,
reached Yz d(nonce_tail false)a ->
reached(nonce_tail false)a(Yh guestFn_start_child)site ->
evaluate(Yh guestFn_start_child,site)=(r,final) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
Ya site(strlit "kind")(n2w 2) ->YiE site Yfw ->
Ya site(strlit "out_start")(n2w 0) ->Ya site(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->Ydp a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n YF<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
Ycv bs tx msg fence first a sender ->Yb4 a bs tx msg fence first ca ->
Ya site(strlit "cm")m ->Ya site(strlit "contract_address")ca ->
Ya site(strlit "child_mark")sp ->Ya site(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) ->
Yj site m 16=panSem.Word sender ->Yj site m 32=panSem.Word ca ->
Yj site m 152=Yj a ev 168 ->Yj site m 160=Yj a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) ->
Yj site m 40=panSem.Word gas ->Yj site m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH d final ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF d final ev rec).

Lemma Yckl(d:S)ev rec:
w2n rec+104<=w2n ev ->YfDk d ev rec ->YfoJ d ev rec.
Proof.
intros Gap Next a stop gas o Path Ma
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & T & Sender & Key & J & Floor & Ca & New)Q Len Arg Budget Flow Run.
pose proof(proj1(proj1 Q))as Stack.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Cap).
rewrite Sp in Ptr;injection Ptr as <-.
destruct(Yek5 a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Gx & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yelk x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Gx Flow Body)as(m & caller & mid & bank & Visit & Cm & Cs & Ms & Fs & _ & Fits & Room & Gl & From & To & A & B & Outside & Gas & Bank & Tail & Exit).
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(path_mapped _ _ _ _ Mx Visit)as Mc.
destruct(YbE2 caller mid m sp fp ca o(proj1 Mc)Cm Ms Fs Cs Flow Tail)
as(site & final & r & Site & Frame & Msg & Kind & MarkSite & MemMark & Start & Size & Contract & Scalar & Child & End2 & Result).
assert(Back:Yl stop=Yl final)by exact(eq_trans End(eq_trans Exit End2)).
right;change((exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH d(Yl stop)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF d(Yl stop)ev rec)).
rewrite Back.
refine(Next a site final m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first Path
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Site))Child Result Kind Scalar Start Size
Q Len Budget Floor J T Key New Msg Contract MarkSite MemMark Low Fits Room Cap _ _ _ _ _ _ _ _).
all:try(rewrite(f_equal globals Frame:globals site=globals caller);exact Gl).
all:unfold Yj;rewrite(f_equal memory Frame:memory site=memory caller);assumption.
Qed.
End Qa7r.

Module Qa93.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZi Qbgv QzY QSu QEr Qba4 QaDC Qbgw QSv Qa09 QE0 QavU QasW Qbgx QaRX QaRb QakG QeD Qvg QeH Qas QY Qgw Qan Qga QaK QZ QbF Qap Qbg Qaj QaD QbK QQ Qa6 Qab Qai QJ QaW Qac Qag Qaa QN QG QgS Qbl Qaw.
Import QbgT Qa7r Qb9 QhC QFO Qj9 QdY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Theorem YcoV input ctxt s0 k d u lower ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->YG ev ->w2n rec+104<=w2n ev ->
YfDk d ev rec.
Proof.
intros D start Site U P CallD CutClock Fr Gap a e last m0 sp0 fp sender0 ca bank0 gas o r bs pl rows n bo arr tx log builder msg fence first
Route Next Run Outcome Kind0 Scalars Start0 OutSize Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0.
assert(Time:lower<=clock(snd(evaluate(Yz,d))))by(now rewrite CallD).
destruct(Yi4E bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u lower ev rec
a e last m0 sp0 fp sender0 ca bank0 gas o r D Site U P CallD CutClock Fr Gap Route Next Run Outcome Kind0 Scalars Start0 OutSize
Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0)
as[Fault|
(z & done & m & bank & rv & sender & sp & Ret & Reach & Eval & Back & Tbl & K & Cm & Kind & Sc & Sp & Room & Cap &
Off & Size & Ca & Target & From & Sender & Ptr & Low & Below & Gas & Bank & Ez & Cz & Empty & Obs & Length & Budget)].
{ now left. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
destruct(YaAy Yz d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Sep & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower.
pose proof(Yeb z op bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Tbl)as Tp.
pose proof(Yb2 z op bs tx msg fence first ca(Ya1 z op _ _ _ _ _ E)K)as Kp.
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.

destruct(Yelp op opened entry m ca ev rec child cr gas bank Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other
ltac:(unfold Yj;rewrite Me;exact Gas)ltac:(unfold Yj;rewrite Me;exact Bank))as(Zero & Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite <-(dispatch_journal input ctxt s0 k d _ a _ D Site Route(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ refine(YgF z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(Ya1 z op bs tx msg fence first E owns Rt)). }
assert(Start:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Visit ltac:(cbn;auto))as Em.
pose proof(Ybh9 input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(YeMA d z entry final last ev rec m child cr(n2w 2)Fr Gap Below Fc Sep Cut ltac:(discriminate)
Record Zero Upper(eq_trans(f_equal(@Yx _)Back)End)_ Length _ Paid).
- exact Obs.
- rewrite Total;exact Budget.
Qed.
End Qa93.

Module QuK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 BBPc QaE5 Qa5H QasW QaHx Qho QT Qga QaK Qdi Qa1 Qca Qak QaE Qc6 QQ QaQ QbS Qcy Qbp Qab Qai QaH QcO QJ Qac Qtw QwU QjU QZP Qgd Qec QkL Qbbf Qaa QSU QaR QN Qkf QG Qay.
Import Qa93 Qa7r Qa7q Qa7p Qa5X Qa4E Qa7n Qa4D Qa7m Qb8 Qap QbQ Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YdzA(start head:S)lower(Inv Active:S->Prop):=
Yac4 start head lower Inv Active YbM.

Theorem Yi6P input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->Yb3 start lower ->
(forall x,Inv x ->exists owns,YZ x bs tx msg fence first owns /\YiM head msg owns) ->
let Active:=YgT start head bs pl rows n bo arr tx log buf msg fence first Inv in
YdzA start head lower Inv Active ->
Yac4 start head lower Inv Active YdzI.
Proof.
intros D start main M Sys Path U P TimeSys Seeds Owners Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other Done)|].
assert(Code:w2n b=241 \/w2n b=242 \/w2n b=240 \/w2n b=245)by(cbn[List.In]in In;intuition congruence).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(Ycf head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Root Loop)as At.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Inside:reached driver head YU(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(YajZ _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
assert(NoPrice:~Yer a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Ybik b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
destruct Code as[->|[->|[->| ->]]];reflexivity. }
assert(Writer:List.In(w2n b)Yfi)by(destruct Code as[->|[->|[->| ->]]];cbn[Yfi List.In];auto 24).
pose proof(YAn(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower(N.le_refl _))as(_ & _ & _ & _ & Light & Launch & _).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first Inv Root Owners)as(GS & Creates & AWH & _).
pose proof(Yn _ _ _ _ _ _ Root Loc)as Site.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:Ydp x ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
assert(Result:YlF x y ev rec).
{ change(YlF a(Yl y)ev rec);rewrite EndClock.
destruct(classical_dec(w2n b=241 \/w2n b=242))as[Paid|Unpaid].
2:{ assert(Cr:w2n b=240 \/w2n b=245)by tauto.
assert(Low:lower<clock result)by(rewrite EndClock in Time;exact Time).
exact(YgCm input ctxt s0 k lower D U P AWH Creates head x y j Root Prefix On Run Next
ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Cr
ev rec Live Buf Fr Gap Arena Aligned
(Ycrd input ctxt s0 k lower a result(w2n b)ev rec D U P Site RunCall ltac:(lia)Gap
(Yckk a ev rec Gap
(Yckg input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap
(Ycki a ev rec Fr Gap
(Yckh input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap
(Yckj input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap
(Yckl a ev rec Gap(YcoV input ctxt s0 k a result lower ev rec D Site U P RunCall(N.lt_le_incl _ _ Low)Fr Gap))))))))). }
exact(Yj8I input ctxt s0 k sys lower D U P AWH Light GS head x y j Root Prefix On Run Next
ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Paid
ev rec Live Buf Fr Gap Arena(Yn _ _ _ _ _ _ Path Loc)Sys TimeSys Aligned). }
destruct(YHh(dec_clock x)y j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & childmsg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
- split.
+ exact(Ya0w x y base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+ intros _ _ _ _ _;exact(YbuW x y ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(YdC0 x y ev rec tail root stack base credit child fresh kind childmsg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align & Debit).
split;[exact Align|intros _ _ _ _ _;exact Debit].
Qed.
End QuK.

Module QuZ.
Import Qnb QaIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ Qai QJ QN QG Qbh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ycie(x y:S):=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YD y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
YdV x y parent prev /\Yj y parent 32=Yj x parent 32.

Lemma YfDD input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->
YbL start x ->YbM(dec_clock x)y j ->
Ycie x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(YaLy input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:YdV x y parent prev)by(intros a A;exact(W a(or_introl A))).
intros c r p b tail(A & B & Ch0).
pose proof(proj1 Ex)as(Ev & Cur & _);unfold YD in Ev.
rewrite Ev in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(Ylb x _ _ _ Ch _ Ch0)as Eq;injection Eq as <- <- <-.
refine(conj R5(conj R6(conj Obs _))).
apply W;right;exists 32;split;[cbn;tauto|reflexivity].
Qed.
End QuZ.

Module QxY.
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

Import QgD QoW QuZ QarR Qb3W Qap Qae QZ QaE Qcc Qcf QbaZ QhR Qpa QTz QdA QY Qh8 Qep QdI Qcz QiR Qdi Qa1 Qbj Qa5 QQ QbZ QcO QJ Qac QaGD Qje Qi0 Qaa QgS QcC.
Import QaFK Qacw QtY QuO Qas QaL Qvk Qcj Qku QuE QxF Q8i Qada QarX Qbh.
Import Qbsf QauK Qae7 Qjq QN QU.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YhoI(start s en z t:S)child top p r tail base n:
YbL start s ->YaK s child top((p,r)::tail) ->
YBO s base n ->YjD s en ->
mapped z ->Yce t ->
(Yl t=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl t=Yl u) ->
Ycie s t ->YG p ->scratchStart<=w2n r ->w2n r+104<=w2n p ->
spendable z p<=spendable en p+spendable en child ->
YAz t base /\YDJ s t n.
Proof.
intros Bank Current Meter Protection M(v & b & _ & _ & _ & Stack)End Words Fr Lo Gap Paid.
destruct(Words child top p r tail Current)as(A & C & Obs & Len).
pose proof Stack as(V & B & _);unfold YD in V,A;rewrite A in V;injection V as <-;rewrite C in B;injection B as <-.
assert(Tail:spendable t p<=spendable z p).
{ change(spendable(Yl t)p<=spendable(Yl z)p).
destruct End as[Eq|(h & u & H & Run & U)];[rewrite Eq;reflexivity|].
assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya0 u p r)by(change(Ya0(Yl u)p r);now rewrite <-U).
rewrite U,<-H;exact(proj2(YfA4 h u p r Mh L Fr Gap Run)). }
refine(Yerf start s en t child top p r tail base n Bank Current Meter Protection A C _ _
(N.le_trans _ _ _ Tail Paid)).
all:pose proof(proj1 Protection)as High;change(w2n Yy)with scratchStart in High.
- intros a H;rewrite Obs by exact H;symmetry;apply High.
destruct H as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia.
- rewrite Len;unfold Yj;symmetry;apply High;destruct Fr as(_ & Hi & _).
change(w2n p+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Section Cleanup.
Context(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Lemma Yi6g(start pre en:S)child0 rec0 p0 prev0 tail:
YbL start pre ->YaK pre child0 rec0((p0,prev0)::tail) ->
YG p0 ->YjD pre en ->YkO en p0 prev0.
Proof.
intros Bank Chain Fp Hentry.
pose proof(Ybcz start pre child0 rec0 p0 prev0 tail
(YbUb start pre Bank)Chain)as Bk.
destruct(proj1(Ya99 pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
assert(Slot:forall i,i<=232 ->Yj en p0 i=Yj pre p0 i).
{ intros i Small;unfold Yj;rewrite(proj1 Hentry).
- reflexivity.
- destruct Fp as(LowP & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yh3,Ybh;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as <-.
rewrite Slot,K in Ac by lia;injection Ac as <-;exact Side.
Qed.

Definition Yf7x(x:S) (cut:N):=
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->Yau en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->cut<=clock z ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(kind=n2w 2 ->forall sn t,reached Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")m ->
evaluate(Yco,sn)=(None,t) ->cut<=clock t ->
returned_deposit en en t child m ->
Ydzy en t child rec m bs tx msg fence first[(p,r)])).

Lemma Yf7p(start x y:S)base credit j:
mapped x ->YbH bs tx log bo arr floor ->Yau x ->
payment_packet start bs tx msg fence first x ->
receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall p rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word p ->holds(suspended_output p rec)(memory x)) ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
YbLS x bs tx msg fence first ->YbL start x ->Yce y ->YBO x base credit ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->Ycie x y ->Yf7x x(clock y) ->
YAz y base /\YDJ x y credit.
Proof.
intros M Geo Links Packet Journal Outputs Storage Created Bank St Meter Run On Clean Words Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof Bank as(ev & cur & rest & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(Act & C & _).
pose proof(Storage ev cur rest(conj Act(conj C Spill)))as Head.
destruct(Y7T mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
Mid Geo(Yb8 x mid Eq Links)
(YiB _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Eq Head)Epi)as(Ge & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yb8 ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
pose proof(Yn _ _ _ _ _ _ Hit(Yn _ _ _ _ _ _ A At))as SitePath.
pose proof Parent as(_ & _ & _ & _ & Lo & Between & Room & Fr & Gap & _).
assert(Low:scratchStart<=w2n r)by lia.
pose proof(Yi6g start x en child rec p r tail Bank(proj1 Parent)Fr Protection)as RoomBank.
assert(Debit:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
spendable z p<=spendable en p+spendable en child).
{ intros result Call Flow.
pose proof(Site mid ep en z result child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(Ya4 _ _ _ _ _ _ _ _ SitePath Run Call)Flow)as Creation.
destruct(YcTv start x mid ep en child rec p r tail kind m bs pl rows n bo arr tx log buf msg fence first floor
M Bank Parent Packet Journal Geo(Storage child rec _(proj1 Parent))Eq Epi Same
(Outputs p rec(proj1(proj2(proj1 Parent))) (proj1(proj1(proj2 Parent)))))as(Park & Ready).
destruct(classic(kind=n2w 2))as[K|K].
{ subst kind.
exact(Yi4G x en z bs pl rows n bo arr tx log buf msg fence first child rec p r m tail result(clock y)
Parent Me(Yi4L x en bs pl rows n bo arr tx log buf msg fence first
child rec p r m tail(clock y)Parent Me RoomBank Ready(YenQ start x en bs pl rows n bo arr tx log buf msg fence first floor
child rec p r m tail(clock y)Me Bank Protection Parent Gen Geo Ready Park
(YaP9 start x mid ep en bs tx msg fence first(proj1 Mid)Eq Bank Created Epi Test Same Prot)
(Creation eq_refl)))Flow Call
(Ya4 _ _ _ _ _ _ _ _ SitePath Run Call)). }
exact(Yi5I x en z bs pl rows n bo arr tx log buf msg fence first child rec p r kind m tail result
Parent K RoomBank Me Ready Flow Call). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- pose proof(Debit _ Call
(or_introl(ex_intro _ rv eq_refl)))as Pay.
exact(YhoI start x en z y child rec p r tail base credit Bank(proj1 Parent)
Meter Protection(YP _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Words Fr Low Gap Pay).
- pose proof(Debit _ Call
(or_intror(ex_intro _ exn eq_refl)))as Pay.
refine(YhoI start x en z y child rec p r tail base credit Bank(proj1 Parent)
Meter Protection(YP _ _ _ _ Call Me)St _ Words Fr Low Gap Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QxY.

Module Qmk.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YMX {F}(s:state 64 F)dir lo hi(small large:word 64->N->Prop):
(forall p len,small p len ->large p len) ->
YeO dir lo hi small s ->YeO dir lo hi large s.
Proof.
intros Incl(h & ps & rs & zs & ix & Ptr & Fr & RegionSpan).
exists h,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick & RegionBounds).
exact(conj(Incl p len Pick)RegionBounds).
Qed.

Definition YeyS(start head:state 64 HostMemory.HostMemory)lower(Live:state 64 HostMemory.HostMemory->Prop)
bs pl rows n bo arr tx log buf msg fence first :=
forall cut x,lower<cut ->cut<clock x ->Yq7 head cut ->
QbE.driver_prefix head x ->Yal Yap x=true ->live_history Live head x ->Live x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
Yf7x bs tx msg fence first x cut.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Local Abbreviation S := (state 64 HostMemory.HostMemory).
 
Definition Ycel(x:S):=
YeO dir(w2n arr+128) (w2n tx)owns x /\
exists sel,YeO dir(w2n arr+128) (w2n tx)sel x /\Yf9 sel x /\
forall b len,sel b len ->owns b len.

Definition Yd6k(start head a:S)(op:word 8)lower:=
exists pre,QbE.driver_prefix head pre /\Yal Yap pre=true /\
lower+1<=clock pre /\Yl a=Yl pre /\live_history L head pre /\
YgT start head bs pl rows n bo arr tx log buf msg fence first L pre /\
Yhu bs pl rows n bo arr tx log buf msg fence first pre /\
((w2n op=60 \/List.In(w2n op)YmA) ->YdU a) /\
Ycel pre.

 
Definition YapO(s:S)lower cut :=
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a cut ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Definition YKp(start s:S)lower :=
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd6k start s a op lower ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).


Definition Yb62(start s:S)cut:=
forall x,live_history L s x ->Yal Yap x=true ->cut+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x /\
Yhu bs pl rows n bo arr tx log buf msg fence first x /\
Ycel x.

Theorem YdfD(start s:S)lower:
code start=Yi ->reached QG.entry_call start driver s ->
YKp start s lower ->
(forall cut,lower<=cut ->YjL s cut L ->
YapO s lower(cut+1) ->Yb62 start s cut) ->
forall cut,lower<=cut ->YjL s cut L ->YapO s lower cut.
Proof.
intros Code At Writers Build.
enough(All:forall budget:nat,forall cut,lower<=cut ->clock s<=cut+N.of_nat budget ->
YjL s cut L ->YapO s lower cut).
{ intros cut Le;exact(All(N.to_nat(clock s))cut Le ltac:(lia)). }
induction budget as[|budget IH];intros cut Le Size Fuel.
- intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre & Past & On & Tick & Same & Hist).
pose proof(YaH _ _ _ _(Ycf s pre Past));lia.
- assert(Previous:YapO s lower(cut+1)).
{ apply IH;[lia|lia|].
intros x Past On Tick;exact(Fuel x Past On ltac:(lia)). }
pose proof(Build cut Le Fuel Previous)as Heads.
intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre & Past & On & Tick & Same & Hist)Live.
refine(Writers a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time _ Live).
destruct(Heads pre Hist On Tick)as(Active & Storage & Limit).
exists pre;refine(conj Past(conj On(conj _(conj Same(conj Hist(conj Active(conj Storage(conj _ Limit))))))));[lia|].
intro Need;exact(proj1(YFs start a pre Code
(Yn _ _ _ _ _ _ At Hit)Same(Fuel pre Past On Tick Hist a op Same Hit Fetch(or_intror Need)))).
Qed.
Lemma Yb0P input ctxt s0 k sys(s:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->code start=Yi ->reached QG.entry_call start driver s ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
YZ s bs tx msg fence first owns ->YiM s msg owns ->
(YmQ(YcY s) ->Yob s bs msg(YcY s)) ->
(forall child,YD s child ->Ybf s child msg) ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->YqW start bs pl rows n bo arr tx log buf msg fence first(YcY s)) ->
Yln(YcY s) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
YeyS start s lower L bs pl rows n bo arr tx log buf msg fence first ->
(forall cut,lower<=cut ->YjL s cut L ->
(forall x,live_history L s x ->Yal Yap x=true ->cut+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->Yal Yap x=true ->cut+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,Ydx L s a cut ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Yf9 sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,Ydx L s a cut ->Yf9 sel a) ->
forall x,live_history L s x ->Yal Yap x=true ->cut+1<=clock x ->
Ycel x) ->
YKp start s lower ->
YjL s lower L /\YapO s lower lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Seed Sys Path TimeSys Log Pending Limits Supply.
assert(Map:mapped start)by exact(conj Code(YQ guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,YZ x bs tx msg fence first owns ->Yagv x).
{ intros x(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(After:w2n log+YH<=w2n tx)by(destruct Geo as(_ & JEnd & Gap & Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Build:forall cut,lower<=cut ->YjL s cut L ->
YapO s lower(cut+1) ->Yb62 start s cut).
{ intros cut Le Fuel Dispatch.
assert(Uc:YC QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->cut<=clock b ->Ydx L s a(cut+1) ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End(pre & Prefix & Guard & Tick & Same & Hist)Live Writer
wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia)
(ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist)))))Live Writer wide Choice More
steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(Yart bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel DispatchAt)as Step.
destruct(Yaav bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel Step DispatchAt)as(Regions & Heads).
destruct(Seeds cut Le)as(_ & _ & _ & _ & Light & LaunchReady & Layout & Clean).
assert(Uc1:YC QG.entry_call start(cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:YB QG.entry_call start(cut+1))
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->YZ y bs tx msg fence first owns /\
Yak y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau y).
{ intros y((R & Link) & _);exact(conj(proj1 R)(conj(Yd8 y bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
destruct(YaOz input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L
D At Uc1 Pc1 Front(proj1 Geo)After Bound Geo(fun z Pr G Time=>Fuel z Pr G ltac:(lia))Query0 Journal Tables
Heads Light LaunchReady Regions Layout Clean)as(Packets & Buff & Writers & Motion & Steps).
assert(Every:forall x,live_history L s x ->Yal Yap x=true ->cut+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(YWo input ctxt s0 k s(cut+1)bs pl rows n bo arr tx log buf msg fence first L
D At(proj1 Geo)After(fun B=>Entry ltac:(lia))Packets Steps x Hist On T). }
assert(Storage:forall a,Ydx L s a cut ->exists frames,
Yfm bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x & Pr & On & T & Same & Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
exists(cons(ev,rec)tail).
exact(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Same
(Every x Hist On T ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->Y3w s(clock last-1)).
{ refine(YcTQ input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L
D Map At Uc Pc Front(proj1 Geo)After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full & Stack & Own0 & Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage
(fun sel=>Yb45 s cut bs pl rows n bo arr tx log buf msg fence first L sel M
Storage Moves)x Hist On T). }
pose proof(YdfD start s lower Code At Supply Build)as Derive.
assert(Banks:forall cut,lower<=cut ->YjL s cut L ->
forall x,live_history L s x ->Yal Yap x=true ->cut<clock x ->YgT start s bs pl rows n bo arr tx log buf msg fence first L x).
{ intros c Le Fuel x H On T.
apply(proj1(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x H On ltac:(lia))). }
assert(Chains:forall cut,lower<=cut ->Yq7 s cut ->
forall x,live_history L s x ->Yal Yap x=true ->cut<clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x).
{ intros c Le Prev x Hist On T.
pose proof(YXL s c L Prev)as Fuel.
exact(proj1(proj2(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x Hist On ltac:(lia)))). }
assert(Cleanup:YdzA start s lower L(YgT start s bs pl rows n bo arr tx log buf msg fence first L)).
{ intros x y Prefix On Run Next Time Hist Lx Ly Past Active Arena base credit Meter Cap j Work Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Strong:clock y<clock x)by lia.
pose proof(Chains(clock y) (N.lt_le_incl _ _ Time)Past x Hist On Strong)as Store.
destruct(Seeds lower(N.le_refl _))as(_ & _ & _ & _ & _ & _ & Layout & Residual).
assert(BW:Ycie x y).
{ refine(YfDD input ctxt s0 k lower s x y j D Layout _ _ Residual At Prefix On Run Next ltac:(lia) (proj1(proj1 Active))Clean).
- intros p w f args b ls sh C0 S A E B;exact(U p w f args b ls sh C0 S A E ltac:(lia)).
- intros tag w sp fp S B;exact(P tag w sp fp S ltac:(lia)). }
exact(Yf7p bs pl rows n bo arr tx log buf msg fence first floor start x y base credit j
(path_mapped _ _ _ _ M(Ycf s x Prefix))Geo(proj2(proj1 Lx))
(proj1(proj2 Active)) (proj2(proj2(proj2 Active))Prefix Lx x eq_refl)
(proj1(Residual s x y j At Prefix On Run Next Clean ltac:(lia) (proj1(proj1 Active))))Store
(YadN bs tx msg fence first x(proj2(proj1 Active))) (proj1(proj1 Active)) (proj2 Ly)Meter Run Next Clean BW
(Pending(clock y)x Time Strong Past Prefix On Hist Lx Active Store)). }
pose proof(Yi4e input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys Front U P Log After
(Yi6t input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys U P Chains
(Yf8d input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path Seeds
(Yi6K input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first owns L
D Map Sys Path TimeSys U P Query0(fun x Live=>proj1(proj1(proj1 Live)))
(Yf7r input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path U P Seeds
(Yi56 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys U P
(Yi6P input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path U P TimeSys Seeds
(fun x Live=>ex_intro _ owns(conj(proj1(proj1(proj1 Live)))Query0))Cleanup)))))))as Debits.
assert(Move:Yb0N start s lower L(YbL start)).
{ intros x y Pfx On Run Next Time Hist A B Prev _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
exact(Debits x y Pfx On Run Next Time Hist A B Prev
(Banks(clock y)ltac:(lia) (YXL s _ L Prev)x Hist On ltac:(lia))). }
enough(Fuel:YjL s lower L)by exact(conj Fuel(Derive lower(N.le_refl _)Fuel)).
intros last Past On End History.
assert(Prev:Yq7 s(clock last-1)).
{ refine(Ydzr input ctxt s0 k s lower L(clock last-1)D Map At U P Seed ltac:(lia)_(fun c Le F x H G T=>proj1(proj1(Banks c Le F x H G T)))Move).
intros x Prefix Guard Time.
pose proof(YbqR L s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E Live Succ];subst.
- destruct(Block s Reg)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
- exact(Block x(proj1(proj1(proj1(Succ Guard))))). }
exact(YXL s _ L Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End Qmk.

Module Qaj3.
Import QbE QjU QTz Qpa Qbsf Qae7 Qep.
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
Import Qb9 QY QdI Qcz QZ QaE Qc6 QQ QaQ Qcy Qab QcO QJ QaW Qac QaFV Q5v Qmk QaH7 Qmz QcU Qic QjA Qaa QN Qaz QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Theorem YeyJ start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)) ->
forall x a ep en z result child rec parent prev pm tail,
QbE.driver_prefix head x ->L x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x ->
Yl a=Yl x ->evaluate(Qep.epilogue_call,a)=(None,ep) ->
Yl en=Yl ep ->mapped en ->YjD x en ->
reached driver head Qcz.finish_body en ->
Yq9 x en child rec parent prev(n2w 2)pm tail ->
evaluate(Qcz.finish_body,en)=(result,z) ->lower<=clock z ->
forall mid,returned_deposit en en mid child pm ->
Ydzy en mid child rec pm bs tx msg fence first[(parent,prev)].
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev pm tail
Prefix Lx((Bank & _) & (Full & Floor & Own & _) & _ & Journal)
Same Epi Entry Me High At
(Chain & _ & _ & Fc & LowRec & Gap & Ahead & Fr & RoomP & _)
Run Time mid Ret.
pose proof(Ycf head x Prefix)as Loop.
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
assert(ZeroX:Yj x child 160=panSem.Word(n2w 0)).
{ pose proof(proj1 Ret)as Clean.
unfold Yj in Clean;rewrite(proj1 High)in Clean;[exact Clean|].
change(w2n Yy)with scratchStart.
destruct Fc as(Low & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(A:YD a child)by(change(YD(Yl a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yj a child 160=panSem.Word(n2w 0))by(change(Yj(Yl a)child 160=panSem.Word(n2w 0));rewrite Same;exact ZeroX).
pose proof(eq_trans Entry(eq_trans(YbLR a ep child(proj1 Ma)A Z Epi)Same))as Frame.
destruct(Journal Prefix Lx en Frame)as(_ & _ & _ & _ & _ & _ & _ & Names).
pose proof(YfV x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(proj1(proj1 Lx)))as Reg.
pose proof(proj2(proj1(Yir start x bs tx msg fence first Full Floor Own))child rec _ Chain)as Reserve.
pose proof Bank as(ev & slot & frames & root & stack & Ex & _).
pose proof(proj1 Ex)as(E & Cur & _).
unfold YD in E;rewrite(proj1 Chain)in E;injection E as <-.
rewrite(proj1(proj2 Chain))in Cur;injection Cur as <-.
pose proof(proj1(proj2 Ex))as(base & cap & top & _ & _ & Cursor & Limit0 & _).
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ exact(conj(YgJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me Reg Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Setter en At Names u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as((Move & Keep) & Preserve & Caller).
assert(Order:forall q:word 64,w2n rec<=w2n q ->YZw u q).
{ intros q LimitQ.
destruct(proj1 Ex)as(_ & _ & _ & base0 & h & cap0 & fp & sp & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
rewrite S0 in Cursor;injection Cursor as <-.
exists fp,sp;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros q Q;exact(proj2(Preserve q ltac:(lia)(Order q Q)))|].
destruct Geo as(_ & _ & _ & Tx & _).
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|].
split;[exact Caller|split;[lia|split]].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p r[I|[]]b size Rel q Cell;injection I as <- <-.
destruct Reserve as(O & R & Seg).
assert(Old:Yef x parent b size)by(change(Yef(Yl en)parent b size)in Rel;now rewrite Frame in Rel).
destruct(Seg parent prev(or_intror(or_introl eq_refl))b size Old)as(Held & Above).
refine(Keep O(Pass O(Ya1 x en _ _ _ _ _ Frame O R))b size q Held _ Cell).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.

Theorem YbH1 start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)) ->
YeyS start head lower L bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Owned Room Bound Geo Setter cut x Before After Past Prefix On Hist Lx
Active Storage
a ep en z result child rec parent prev kind pm tail Hit Same Epi Test Path Entry Here Me Links High
Parent
Run Time Flow Kind sn mid Reach Eq K Kid Msg Pre TimeM Ret.
pose proof(Ycf head x Prefix)as Loop.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Inside Hit)
(Yn _ _ _ _ _ _ Path Here))as At.
subst kind.
exact(YeyJ start head lower M Owned Room Bound Geo Setter x a ep en z(Some result)
child rec parent prev pm tail Prefix Lx Active Same Epi Entry Me High At Parent Run ltac:(lia)mid Ret).
Qed.
End Driver.
End Qaj3.

Module QbxB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Open Scope N_scope.
Import QS7 QgW QAo Q9y QC3 QTh QKb Qav Qay QaH Qcd Qar Qjo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QmL QcW.
Lemma YfKx {F}(en sn:state 64 F)rec child parent prev kind message:
lreach(Yh guestFn_finish_child)en Yco sn ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->
Yiq en rec parent prev kind message ->
Ya sn(strlit "child")child /\Ya sn(strlit "kind")kind /\Ya sn(strlit "msg")message.
Proof.
intros R Cur Act(_ & _ & Tag & Msg).
pose proof(Qa3.lr0(Yh guestFn_finish_child)en)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)en bd en)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Yco<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Ya59 _ _ _ NW Rl)as ->.

change(FLOOKUP(globals en)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
change(FLOOKUP(globals en)(strlit "ev")=Some v0)in Ev0;rewrite Act in Ev0;injection Ev0 as <-.
lazymatch type of Ev2 with eval ?st _=Some _=>
assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec 16 kind v2 H Tag Ev2)as K;subst v2;clear H
end.
lazymatch type of Ev3 with eval ?st _=Some _=>
assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec 40 message v3 H Msg Ev3)as Q;subst v3
end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- exfalso;refine(Yctg _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End QbxB.

Module Qaoj.
Import QgD Qap.
Import Qaj3 QbxB QaFK Q6i Qacw QaGD Qje Qi0 QauK Qlc QnF Qbj Qa5 Qya QiS QiR Qa3 Qjq QU QcW QaL Qvk Qcf Qas QdA.
Import QbE QjU QTz Qpa Qbsf Qae7 Qep.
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
Import Qb9 QY QdI Qcz QZ QaE Qc6 QQ QaQ Qcy Qab QcO QJ QaW Qac QaFV Q5v Qmk QaH7 Qmz QcU Qic QjA Qaa QN Qaz QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.



Theorem YaV2 start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)) ->
forall a ep en z result child rec parent prev,
Ydx L head a lower ->L a ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
reached driver head Qcz.finish_body en ->mapped en ->Yau en ->
evaluate(Qcz.finish_body,en)=(result,z) ->lower<=clock z ->
YDX en child rec parent prev ->
forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
evaluate(Yco,sn)=(None,mid) ->lower<=clock mid ->
YaBz en mid child rec parent prev[]bs tx msg fence first /\YbFA en mid bs tx msg child.
Proof.
intros M Owned Room Bound Geo Setter a ep en z result child rec parent prev
(x & Past & On & Tick & Same & Hist)Ga Heads Storage Epi Test Entry Site Me Links Run Time Facts
sn mid Path Eq Kind Pre Cut.
pose proof(Heads x Hist On Tick)as Active.
pose proof Active as((Bank & Keys) & Packet & _ & Journal).
pose proof(path_mapped _ _ _ _ M(Ycf head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
assert(Lx:L x).
{ destruct Ga as((R & W) & ev & slot & Fr & Small & Gap & Stack).
split;[split;[exact(YfV a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Same)R)|exact(Yb8 a x(eq_sym Same)W)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(Ya0(Yl x)ev slot);rewrite <-Same;exact Stack. }
assert(High:YjD x en /\YjD a ep).
{ destruct Bank as(ev & slot & tail & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(A & C & _).
pose proof(Storage x Hist On Tick ev slot tail(conj A(conj C Spill)))as Head.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(proj2(proj1 Ga)) (YiB _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_ & Protected & _).
exact(conj(Yn3 x a en(Ymc x a Same)
(Yn3 a ep en Protected(Ymc ep en Entry)))Protected). }
destruct High as(High & Protected).
destruct(YWR start x ep en Bank Test Entry High)
as(kid & slot & par & prev0 & kind & pm & tail & Parent).
pose proof Parent as(Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & RoomP & Act & Cur & Link).
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & _).
unfold YD in Act;rewrite Act in H2;injection H2 as <-.
rewrite Cur in H3;injection H3 as <-.
rewrite(proj1 Link)in H4;injection H4 as <-.
destruct(YfKx en sn slot kid par prev0 kind pm Path Cur Act Link)as(Ch & Tag & Msg).
unfold Ya in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
assert(Output:holds(suspended_output par slot)(memory x)).
{ refine(holds_local _(memory en)(memory x)_ H26).
intros q[(i & I & ->)|(i & I & ->)];symmetry;apply(proj1 High);change(w2n Yy)with scratchStart;
destruct Fr as(_ & End & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite Yq by(cbn in I;lia);lia. }
destruct(YcTv start x a ep en kid slot par prev0 tail(n2w 2)pm bs pl rows n bo arr tx log buf msg fence first floor
Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage x Hist On Tick kid slot _ Chain)Same Epi Entry Output)as(Park & Ready).
pose proof(YaP9 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank
(YadN bs tx msg fence first x Keys)Epi Test Entry Protected)as Frames.
assert(Effect:YcTh en bs tx msg fence first kid slot par prev0 pm lower).
{ refine(YenQ start x en bs pl rows n bo arr tx log buf msg fence first floor
kid slot par prev0 pm tail lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(YeyJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter
x a ep en z result kid slot par prev0 pm tail Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid(Yac _ _ _ _ Path)Eq Tag Ch Msg Pre Cut)as((Words & Kept & Move & Parked) & Reads & _).
split;[|exact Reads].
split;[exact Words|split;[exact Kept|split;[exact Move|]]].
intros p r[I|[]];injection I as Eq1 Eq2;subst p r;exact(Parked par prev0(or_introl eq_refl)).
Qed.
End Driver.
End Qaoj.

Module QafE.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcH QaIu Qlb Qax Qa1 Qbj Qcu QbO Qct Qc6 QbE Qa5 QaQ QfC Qf1 Qao QJ Qbe1 Qo7 QaS Qft Qaa QN.
Import Qab Qew Qah QbM Qcy Qgp QiS QdJ Qad Qaq QQ Qac Qae Qul Qaf QjG QlH Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")YgW)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")YgW YU=true /\
forallb(entry_ok(Yae false)YgW)(functions guestAst)=true /\
keeps_key(Yae false)YgW YU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qus QmO Q7N Qlq Qmr Qva Qc4.







 
End QafE.

Module QVX.
Import Base Classical.
Import words.
Import panSem.
Import Q46 QSk QNj Qcb Qar QY QaI.
Open Scope N_scope.

 
Lemma Ykhr {F}(s:state 64 F)bs arr hp q c len:
Ybhk s bs arr ->Yy3 s bs(Yv q) ->
Yay s hp q ->YV q c len ->w2n arr+128<=w2n c.
Proof.
intros((bw & Slot & ns & nx & (_ & Nodes) & (_ & Next) & Values) & _)
(tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value)Ready Seg.
rewrite Slot in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value)
(Ytj s hp q c len(YaO s hp q Ready)Seg)).
Qed.
End QVX.

Module QKY.
Import QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QaA QlV QcH Qos QalQ Qb9 Qpa Qbdt Qas QY Qep Qah QQ QgK Qo7 Qi0 QN Qaq Qar Qmd Qad.
Import Qcl1 Qa64 QtB QrX QdL QqH Qoc QJ Qac QcC QdI Qf3 QaG.
Import Qta QD3 Quz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YFj {F}(item:table_instance)(seed:word 64->N->Prop)(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
exists hp0 outer sources hp old fresh warm,
(forall p k,seed p k <->Ydz(Ydr arr)item p k \/ Ydu sources p k) /\
Yo t hp0 /\Yia t tx hp0 outer sources /\
YhU t hp0 sources(Ydu sources) /\
(forall w q,YaA before w q ->Yat(Ydu sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
Yf5 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm /\
forall row,List.In row sources ->Yas row=32 ->
low<=w2n(Yv row) /\
Yat(YFn(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.

Theorem Yac6 {F}(item:table_instance)low(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
Yso low t before bs pl rows n bo arr tx log buf msg fence first ->
exists seed,YFj item seed low t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h & outer & src & hp & old & fresh & warm & Rows).
exists(fun p k=>Ydz(Ydr arr)item p k \/ Ydu src p k).
exists h,outer,src,hp,old,fresh,warm;split;[intros;reflexivity|exact Rows].
Qed.
End QKY.

Module QabC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qn8 Quz QaP2 Q6F Qr6 Qaq Qad.
Open Scope N_scope.

 
Definition YKS(buf tx packet p:word 64)k :=
w2n buf+64<=w2n p /\(w2n p+k<=w2n tx \/ w2n packet+96<=w2n p).

Lemma Yc7V(bs arr buf tx packet cut:word 64)item:
w2n bs<w2n cut+176 ->YmG bs arr tx packet item ->
(forall p k,Ydz cut item p k ->w2n buf+64<=w2n p) ->
forall p k,Ydz cut item p k ->YKS buf tx packet p k.
Proof.
intros Low Bands Floor p k J;split;[exact(Floor p k J)|].
destruct J as(Seg & H);specialize(Bands p k Seg);lia.
Qed.

Lemma Yk0E(buf tx msg packet p:word 64)k:
w2n tx+72<=w2n msg ->w2n msg+176<=w2n packet ->YKS buf tx packet p k ->
YS tx 72 p k /\YS msg 176 p k /\YS buf 64 p k /\YS p k packet 96.
Proof. unfold YKS,YS;intros;lia. Qed.

Lemma Yc7U {F}(s t:state 64 F)ws bs pl cut item next hp buf tx packet:
Yo s hp ->w2n packet+96<=w2n hp ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
(forall p k,Ydz cut item p k ->YKS buf tx packet p k) ->
YgI t ws bs pl cut(Ygy s t(Ydz cut item))next ->
YgI t ws bs pl cut(YKS buf tx packet)next.
Proof.
intros H Fit Low High Old Data.
refine(Yv1 t ws bs pl cut _ _ next Data _).
intros p k _[Prior|(_ & _ & From & _)];[exact(Old p k Prior)|].
pose proof(From hp H);unfold YKS;lia.
Qed.

Lemma Yg1l {F}(s:state 64 F)ws bs pl cut item buf tx packet:
w2n tx<=w2n packet ->YgI s ws bs pl cut(YKS buf tx packet)item ->
YgI s ws bs pl cut(fun p k=>YS p k packet 96)item.
Proof.
intros T Data;refine(Yv1 s ws bs pl cut _ _ item Data _).
intros p k _(_ & Gap);unfold YS;lia.
Qed.
End QabC.

Module QaFr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn8 Quz Q5q QbM Qas Qd2 QbC QavT QwY Qzi Qix QaR Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QbrW QPc QfR QK0 QrX QaRd QF9 Qyn.

 
Definition Y19 {F} cut(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item :=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall p k,Ydz cut item p k ->
(forall b len,YuO s sources b len ->YS b len p k) /\
forall h ix,Yo s h ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b len,YV ix b len ->YS b len p k) /\
YZ s bs tx msg fence first(Ydz cut item) /\
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Yld X s dir packet h ps rs zs /\
forall p k,Ydz cut item p k ->Ycr ps rs zs p k).
End QaFr.

Module QEO.
Import QabC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn8 Quz Q5q QbM Qas Qd2 QbC QavT QwY Qzi Qix QaR Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QOK QfR QOr QTr Qcb QsV Qi4 QAk QaG QrX.

Import QbPk QaFr QaP2.

Import QbW.
 
Definition YaRw {F}(mid:state 64 F)ws bs pl cut(tx:word 64)item :=
forall original,YgI mid ws bs pl cut(Ydz cut original)original ->
forall p k,Ydz cut item p k ->w2n p<w2n tx ->Ydz cut original p k.

Lemma Yk1J {F}(s:state 64 F)ws bs pl cut tx item:
YgI s ws bs pl cut(Ydz cut item)item ->
YaRw s ws bs pl cut tx item.
Proof.
intros(_ & _ & (_ & A) & _ & _ & (h & R) & _)other
(_ & _ & (_ & B) & _ & _ & (g & Q) & _).
rewrite A in B;injection B as Same.
pose proof(Ya6 s h g item other(YaO s h item R)
(YaO s g other Q)Same)as Eq.
subst other;intros p k J _;exact J.
Qed.

Definition Y2a {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources :=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
YgI s ws bs pl cut X item /\
((forall p k,Ydz cut item p k ->YKS buf tx packet p k) /\
YaRw mid ws bs pl cut tx item) /\
Y19 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.

Lemma Yc77 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(X:word 64->N->Prop)sources ws item:
let High:=Ydz cut item in
88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall p k,High p k ->X p k) ->
YgI s ws bs pl cut High item ->
(forall p k,High p k ->YKS buf tx packet p k) ->
Y19 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
Y2a cut s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros High Low W Cover Data Clear A.
split;[exact Low|exists ws,item].
exact(conj W(conj(Yv1 s ws bs pl cut High X item Data(fun p k H _=>Cover p k H))(conj(conj Clear(Yk1J s ws bs pl cut tx item Data))A))).
Qed.
End QEO.

Module QaT0.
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
Import Qig Qcvq QaWT QEd QaGT Qb2 QcJ QbR Qb0 QY Qah QU QbH Qaj QaN QaZ QQ Qab Qai QdB Qahh Qaf QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Import QcbD Qn8 QcH Qo7 Qcb QbW Q8L.

 
Lemma Ya42 input ctxt s0 k lower out pl p s ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->
reached Yaq out p s ->YaA s ws item ->w2n pl+64<=w2n ws.
Proof.
intros D start U P At Cut Pl Path(h & _ & _ & _ & _ & Key & _).
destruct(output_payload_world input ctxt s0 k lower out pl D U P At Cut Pl)as(w & W & End).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)Yaq out p s C eq_refl Path)),W in Key.
injection Key as <-;lia.
Qed.

Lemma YcTg {F}(s:state 64 F)ws bs pl0 pl cut X item:
w2n pl+64<=w2n ws ->YaA s ws item ->
YgI s ws bs pl0 cut X item ->YgI s ws bs pl cut X item.
Proof.
intros Low(h & _ & _ & _ & _ & _ & _ & _ & Older & Ready)
(_ & Place & Slot & Size & Order & Table & Loc & High).
refine(conj Low(conj Place(conj Slot(conj Size(conj Order(conj Table(conj _ High))))))).
intros b len Seg.
destruct(Loc b len Seg)as[(_ & Stop)|Upper];[left|now right].
pose proof(proj1(YHH s h item b len(YaO s h item Ready)Seg)).
split;lia.
Qed.
End QaT0.

Module QbAy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QWn QbaT Qa8x QbgD QaBV QaA Qc1J QbR Q3n QbgC Qew Qas QhO QY QT QU Qau QbC Qan QZ Qaj Qfn QaVc Q9f QAH QaHu QbC1 QaRd QQ QKs Qyn Qcs QQA Qab Qai Qbn QaFC QcjL QcIy ProtectedGlobal Qaf QJ QaW Qac QP8 QbZe Qccm QbA QUI Qzi Qes Qix Qaa QDZ QaG QN QMP Qar QG Qaz Qxh QqW Qad QbYM.
Open Scope N_scope.
 
Theorem window_miss_carry(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let Carry:=fun u=>Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA s msg ->
YeL s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
YwR s dir buf tx reserve ->YrR s bs ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->
evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
pose proof(YbsY input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (Ynm s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(Ynm m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yn _ _ _ _ _ _ Full A)as AR.
destruct(YdAQ input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(Ypa s g bs _ En R0)K88 KBo BoArr)as(RowsM & XM).
assert(SgT:=YHG s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yo g h ->Yay g h r ->Yj g bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(Yay(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yv r))in S;now rewrite En in S]. }
destruct(Yd5j reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y0l s g dir buf tx reserve En Span)(YKc s g bs En InitialSep)Read ltac:(lia))as(_ & OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

destruct(Yalt s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl & Ex & Ke & Ka).
destruct(YeTe input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg
ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm & Em & Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yb13 _ _ _ _ Origin Ka)))).
destruct(Yalt m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA & Ea & Ka0 & Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M
(Yad _ _ _ D)AR B Low Hi Align Key SlA Sa(Ypa m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)
as(Sz & _ & Ez & Kz & Iz).
exact(Yalt z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
Theorem window_index_carry(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix fence0 len0 sources(b0:state 64 HostMemory.HostMemory):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y u dir packet) /\ YwR u dir buf tx reserve /\YrR u bs /\Y8(memory u)tx 40=Y8(memory en)tx 40 /\Yq0 en u in
let Carry:=fun u=>Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x(Yh guestFn_idx_start_account)en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy en bs X ->Reg en X ->
aligned 3 buf ->YbA en msg ->
YeL en bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->
evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t -> Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns X) /\YAy a bs X /\YbA a msg).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T & Span & S & W & OrU);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y0l u v dir buf tx reserve E Span)(conj(YKc u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YDH en u v OrU(YB5 u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YQF a b bs tx msg owns X E(Cx Ce))(conj(Yazw a b bs X E Mk)(Ynm a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Move:forall a b,Yl b=Yl a ->Carry a ->Carry b).
{ intros a b E;exact(Yalt a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u /\YeL u bs arr /\Carry u).
assert(Transfer:forall a b,Yl b=Yl a ->Full a ->Full b).
{ intros a b E(T & R & C);exact(conj(Fr a b E T)(conj(Ypa a b bs _ E R)(Move a b E C))). }
apply(Move(Yl t)t(eq_sym(Id t))).
refine(YbDk false en buf Full Carry _ Me _ _ t ret KB
(Transfer en _(Id en)(conj(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen)))Run).
- intros a(_ & _ & Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
split;[exact Loc|apply(Transfer b _(Id b))].
destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _(Yvk g 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YdVz a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA
(or_introl(conj eq_refl eq_refl))Low Hi Own G Dom Byte Words RowsA Above)as(CarryB & RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(YdeM reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YbBF a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YrR b bs).
{ apply(Yao3 a b bs Origin);[|exact(Yach b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YDH en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YbBE a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib))by(rewrite(YkW input ctxt s0 k out a _ D Root OA),<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yq2 false)a)in Reach;pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
exact(window_miss_carry reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P
(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide
(fun h r H R S=>Ca h r H R(or_introl S))Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End QbAy.

Module QbdJ.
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
Import QaYY QaA QbR Qew Qas QhO QT3 QY QT Qah QU QbC Qan Qaj Qfn Qvv Q9f QQ Qa6 Qcs QQA Qai Qaf QJ QaW Qac QJ4 Qix Qei Qaa QN QXn Qar QG Qaz QsV QaO QfG Qcg QbJ Qbm QaT QNs QAO QKU QcE.
Open Scope N_scope.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
 

Theorem YfiV(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let Inv2:=fun u=>Inv u /\Carry u in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->reached YbG b scan_loop first_head ->Yl first_head=Yl b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry b ->evaluate(scan_loop,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0 & Inc0 & Strong & Mark0);pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Row & _).
destruct(Ybg b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))
as(pre & item & post & _ & (Cell & _)).
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X & Inc & Tu & Mk) & Su) & Dsc & W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(YyA u v bs tx buf arr msg owns X E Mk)];exact(YVl reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(Ynm u v msg E Su)]|].
exact(YuP b u v tx wanted(conj Dsc W)(YF3 u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yl first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YF3 b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yl first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:YEH scan_loop first_head Inv2 Ydw).
{ intros x u r It Ev Normal[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(Yih Ydw account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx & Sx) & Dsc & W).
pose proof(Yn _ _ _ _ _ _ Visit It)as At.
pose proof(Ya2M b x tx(Yv item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as <-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybz=Some(ValWord buf)).
{ rewrite(proj2(Yam _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out x _ D Root(Yn _ _ _ _ _ _ OutB At)),<-(YkW input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(YaN _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YlMN reserve input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End & Du & Wu) & Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(YuP b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z(eq_sym(Id z))).
exact(YaII scan_loop first_head Inv2 outer_guard Ydw Step first_head z None(reached_root _ _)Run Logic.I Start2).
Qed.
Theorem Yd5g(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry b ->
evaluate(YbG,b)=(None,final) ->
exists mid,reached YbG b YbX mid /\(Inv mid /\Carry mid) /\
(Yo5 mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as C.
destruct(YauK b final C Run)as(first_head & mid & Visit & Entry & Loop & Tail & Empty & Last).
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(YfiV reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia)CF LV LI LC Cb0 Loop).
Qed.
End QbdJ.

Module QbuQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import QWn QayO QaA Qf8 QbR Qbb QbM Qeb Qew Qas QhO Qm8 QY QT Qah QarM Q6F QU QbC Qan Qaj Qfn QavM QQ Qa6 QlT Qyn Qcs Qab Qai Qdp QJ QbW QP8 QclJ QJ4 Qcwu QbA Qzi Qes Qix Qaa QaG Qac0 QN QMP QXn Qaq Qar QG Qaz QsV Qxh QaO Qcg QbJ Qad Qbm QaT Qcb Qazl QNs.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yae true)Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
 

 

Theorem YfiZ {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
forall(stop:word 64)len0(sources:word 64->N->Prop)b0,w2n msg+176<=w2n fence+len0 ->
Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->
Ybx u msg ->Ybx z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit((Runtime & Cat) & _).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & _ & _ & _ & _ & _ & _ & _ & _ & _ & Regions & (_ & Slab) & _).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tl & _ & Gr & ND & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yale u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(top & more & rs & zs & Grow & _ & End & Keep).

apply(YqU u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold YA in *;lia].
Qed.
Theorem YfiX(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc u bs tx buf arr msg owns X ->
Yr4 reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Ybx u msg ->Ybx fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong & Span & Apart & ReadFloor & CovIx).
destruct Rf as(StrongF & SpanF & SepF & FloorF & _).
destruct Wu as(Cover & Xb & Xp & Cov & LC).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(proj1 Tu)as(hu & os & fs & ws & H & A & L & BsTx & TxF & FM & MF & FH & Block & Ts & Bl & Tl & _ & Gr & ND & _).
rewrite Block in B;injection B as <-.
destruct(Yd5h reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>YaJH u fin hp top X H T))as(_ & Origin & _ & _).
set(key:=YE bs)in *.
destruct Ord as(KeyLo & KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ fs spec Tl Member)as(xs & q & ys & Eq & Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybb u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YS key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YS in *;lia. }
destruct Rq as(Slot & _).
pose proof(w2n_lt fence).
destruct(YaM6 u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top & Pt & _ & Grow & _) & _ & Keep).

apply(YqU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold YS;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YS in *;lia.
Qed.
Theorem YfiY(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x(Yh guestFn_idx_start_account)u ->
FLOOKUP(globals u)Ybz=Some(ValWord buf) ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy u bs X ->
Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
Yr4 reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
Ybx u msg ->Ybx fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
assert(Initial:YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X u dir packet) /\ YwR u dir buf tx reserve /\YrR u bs /\Y8(memory u)tx 40=Y8(memory u)tx 40 /\Yq0 u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(YB5 u u eq_refl))))).
pose proof(proj1 Input)as(hu & os & fs & ws & H & A & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & ND & _).

set(K:=fun(b:word 64)(len:N)=>b=msg /\len=176).
assert(KBd:forall h b len,Yo u h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b).
{ intros h b len Hh(-> & ->);assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in *;change(w2n YF)with 2701132496 in *. lia. }
assert(KBf:forall b len,K b len ->YS b len buf 64)by(intros b len(-> & ->);right;lia).
assert(K72:forall h r,Yo u h ->Ybb u h r ->Yj u bs 72=Word(Yv r) ->Yat K r).
{ intros h r Hh R Gr72.
destruct(YCD _ _ _ 6%nat YaC Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(Yj u bs 72=Word(Yv q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(Ya6 u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w(-> & ->)Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YS in *;lia. }
assert(KAI:forall h r,Yo u h ->Yay u h r ->FLOOKUP(globals u)(Yae false)=Some(ValWord(Yv r)) ->Yat(YtV K buf)r).
{ intros h r Hh R N b len c w[(-> & ->)|(-> & ->)]Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold YS in *;lia.
- destruct(proj2 Input)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & ApartAI & BufAI & _).
assert(r=ai).
{ apply(Ya6 u h hc r ai(YaO u h r R)(YaO u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(YfiO reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(YqU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End QbuQ.

Module QbuR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import QayO QaA QbR QbM Qew Qas QhO QbnG Qm8 QY QT Qah QblQ QbrR QU Qbes QbC Qck Qan QZ Qaj Qfn Q9f QavM QaNy QQ Qa6 Qyn Qcs Qab Qai Qdp Qbn Qaf QJ Qac QJ4 QUI Qes Qix Qfy Qaa QTr QaG QaR QN QXn QaAk Qaq Qar QG Qaz QsV QqW Qcg QbJ Qad Qcb Qazl QNs QbnF QU0 Qbxg.
Open Scope N_scope.
 

Theorem YfiP(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->
w2n buf+64<=w2n tx ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(YE bs)+52<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->
YeL(Yl caller)bs arr ->YeL((Yl fin))bs arr /\(forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off /\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan BufTx Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X & Inc & T & Mk) & Sc) & _ & _).
destruct(YVl reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
pose proof(Ypa(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(Yeiy u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_ & Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(Ypa fin(Yl fin)bs _(Id fin)Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(YcLC u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qbes.YbR2;lia)(bo+n2w off)%w ltac:(lia)ltac:(lia)ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold YA in G;destruct Ord as(Ob & _);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold YA in G;lia).
change(memory fin y=memory(Yl caller)y).
rewrite(YcLC u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qbes.YbR2;lia)y Y88 YBuf Ky).
reflexivity.
Qed.

Theorem YfiS(reserve:word 64->N->Prop)(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
YeL u bs arr ->YeL(z)bs arr /\(forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off /\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _)_ Ru.
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
destruct(Yd77 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv
M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_ & Rz).
destruct(YYu u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group & Cat).
destruct(Yc8g start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv
M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep & _).
split;[exact Rz|split].
- intros y G Ly Ky;unfold YA in G;exact(Keep y ltac:(lia)ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia)ltac:(lia)).
Qed.

Theorem YfiQ(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->
FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
aligned 3 buf ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->
YeL(Yl caller)bs arr ->YeL((Yl fin))bs arr /\(forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off /\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_ & Sc) & _)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(Ya1H start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybz=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybz=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaD=Some(ValWord nib));now rewrite Fr).
pose proof(Ypa(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(Ygan input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yq8 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(Ynm(Yl caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)
as((_ & Obs) & Rf & Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(Ypa fin(Yl fin)bs _(Id fin)Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(Yl caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in *;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold Ybp,journal_output_regions,YJu;right;right;right;left;left;right;left;split;reflexivity|unfold YA;lia].
Qed.
Theorem YfiR(reserve:word 64->N->Prop)(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
(forall b1 len,sources b1 len ->w2n fence0<=w2n b1 /\w2n b1+len<=w2n fence0+len0) ->
Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
Yj1 b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _) (((Y & _ & Rz & _) & _) & _)Inside(SlabU & Ex & Kb & Kai).
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/ sources p k).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct(YfmH start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0
M Base Root Target Look Build Here Run Low(conj Ex(proj2 SlabU))Key)as(Next & CatZ).
refine(conj(conj(proj1(proj1 Rz))CatZ) (conj Next(conj _ _))).
- exact(YfmI start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources
M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt & Cat).
pose proof Rt as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & StrongU & Sep & Name & Width & Start & Ready & Away & Scratch & Safe & Floor & CatBound & Regions & ((Packet & Heat) & Slab0) & IX).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(Yale u tx h old fresh _ parts records zones T Group Sep Key))
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Closed:keeps_key(Yae false)Y9v cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans(Yao _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(YE0 u z h hz index q(YaO u h index Ready)
(YaO z hz q ReadyQ)ltac:(congruence)_).
intros a W;exact(Keep(Yv index)88 a(Safe _ _(or_introl(conj eq_refl eq_refl)))W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End QbuR.

Module Qcl2.
Import QBr.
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
Import QayO QaA QaBI QbR QbrU QbrV Qew Qas QhO Qm8 QT QbrT QbC Qan QGa Qaj Qg6 Qfn Qvv Q9f QaNy QQ Qa6 QlT Qyn Qcs Qab Qai QJ Qac QbAy QbdJ QJ4 QbuQ QdM QbuR Qix Qaa QaR QXn Qaq QG Qaz QsV Qxh QwS Qvu QfG QqW Qcg QbJ QaLm QbjY QKU.
Open Scope N_scope.
 

 
 

Theorem window_handoff_interval(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):
let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->Ybx u msg in
let Carry:=fun u=>Yj1 b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n slab<=w2n p /\ w2n p+k<=w2n slab+len0) ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->
evaluate(YbG,b)=(None,final) ->
exists mid,reached YbG b YbX mid /\(Inv mid /\(YcB b bs ->YcB mid bs) /\WarmAt mid /\Carry mid /\Ykj b mid tx /\account_snapshot b mid bs tx /\YnL b bs bo arr tx buf lo mid /\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\
(Yo5 mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;lia).
destruct Ord as(OrdA & OrdB);pose proof(conj OrdA OrdB:Yah bs tx)as Ord.
assert(K88:88<=w2n(YE bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YE bs)<=w2n bo)by lia.
assert(Move:forall u v,Yl v=Yl u ->Carry u ->Carry v).
{ intros u v E;exact(Yalt u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YE bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(Yd5g reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcB b bs ->YcB u bs) /\WarmAt u /\Carry u /\Ykj b u tx /\account_snapshot b u bs tx /\YnL b bs bo arr tx buf lo u /\(forall a,YA tx 72 a ->memory u a=memory b a))
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YSI b tx)(conj(Yja b bs tx)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))Run).
- intros u v E(Link & Mu0 & Src & Snap & Emp & (C1 & C2 & C3 & C4) & C5);split;[intro R;exact(YmT u v bs E(Link R))|];split;[intros Eq Fit;change(Ybx(Yl v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YCo b u v tx E Snap)|];split;[exact(YdM b u v bs tx E Emp)|];split;[split;[exact(YKV u v bs tx buf arr E C1)|split;[exact(Ypa u v bs _ E C2)|split]]|].
+ intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+ intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link & Mu0 & Src & Snap & Emp & (Cu & C2 & C3 & C4) & C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X & _ & Ru & _) & _) & Ret & _);destruct Iz as(((Y & _ & Rz & _) & _) & _).
destruct Tx as(X0 & _ & R0 & _).
pose proof(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd7 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(Ydgo start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base
(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build(Yn _ _ _ _ _ _ Xr At)Ex Msg
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h & r & Ptr & Row & Field & W & Read).
destruct(Y83 x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(YfiZ start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f vs cmd ls rt rv M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(Yfi2 reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer & Em) & P1 & T1).
destruct(YfiS reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2 & Wz & Bz).
split;[exact(YfiR reserve start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YHo b u z _ _ tx Snap Ex Outer)|].
split;[exact(Ycb b u z bs tx Emp Em)|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(Ya1H start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybz=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybz=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaD=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(YVl reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(_ & Xb & Xp & IndexCov & _).
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(YVl reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0 & _ & R0 & _).
pose proof(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd7 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YKV(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(YmT fin _ bs(Id fin)).
exact(YdAK input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align
(Ynm(Yl caller)u msg eq_refl Sc) (YmT(Yl caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1 & _ & R1 & _).
destruct(YfiQ reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap
(Yd7 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2 & Wf & Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybx fin msg);exact(YfiY reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(Ynm(Yl caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU & SpanU & SepU & _).
exact(window_index_carry reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov
(conj RegU(conj SpanU(conj SepU(conj eq_refl(YB5 u u eq_refl)))))Align
(Ynm(Yl caller)u msg eq_refl Sc)(Ypa(Yl caller)u bs _ eq_refl C2)
K88 KBo24 BoArr128 ArrBuf Above(Move(Yl caller)u eq_refl Src)Ev Ct). }
enough(PT:(YNA u fin tx /\account_snapshot u fin bs tx) /\YjJ(Yl fin)bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(YCo b fin _ tx(Id fin)).
exact(YHo b u fin _ _ tx(YCo b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdM b fin _ bs tx(Id fin)(Ycb b u fin bs tx(YdM b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YKV fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YfiU reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(Ynm(Yl caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(YfiP reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Hi Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2 & Wf & Bf).
split.
{ intro Rb0.
pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X & _ & T & _) & _) & _).
pose proof(YVl reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
apply(YmT fin _ bs(Id fin)).
exact(YdnH u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YmT(Yl caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybx fin msg).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(YVl reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(YVl reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(YfiX reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(Move(Yl caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YdnG u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su
(Ypa(Yl caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YNA u fin tx /\account_snapshot u fin bs tx) /\YjJ(Yl fin)bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(YCo b fin _ tx(Id fin)).
exact(YHo b u fin _ _ tx(YCo b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdM b fin _ bs tx(Id fin)(Ycb b u fin bs tx(YdM b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(YVl reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(YVl reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YKV(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YKV fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YfiT reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.

Theorem window_handoff_sources(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):
let Carry:=fun u=>Yj1 b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
Ybx b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->
evaluate(YbG,b)=(None,final) ->
exists mid,reached YbG b YbX mid /\(Inv mid /\(YcB b bs ->YcB mid bs) /\Ybx mid msg /\Carry mid /\Ykj b mid tx /\account_snapshot b mid bs tx /\YnL b bs bo arr tx buf lo mid /\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\
(Yo5 mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h & os & fs & ws & _ & _ & _ & _ & HT & _).
intros p l S;destruct(Inside p l S);lia. }
destruct(window_handoff_interval reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed Run)
as(mid & Site & (At & Link & Order & Rest) & End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qcl2.

Module QbZm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn8 Quz Q5q QbM Qas Qd2 QbC QavT QwY Qzi Qix QaR Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QbrW QPc QfR QK0 QrX QaRd QF9 Qyn.

Import QaFr QP8.
Lemma Yc71 {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop cut:word 64)X sources item:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let High:=Ydz cut item in
(forall p k,High p k ->Yj1 b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p /\l=k)) ->
YwR s dir buf tx High ->
(forall p k,High p k ->forall q l,Ydu sources q l ->YS q l p k) ->
YZ s bs tx msg fence first High ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Yld X s dir packet h ps rs zs /\
forall p l,High p l ->Ycr ps rs zs p l) ->
Y19 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns High Carry Window Peer Tables Group.
split;[|exact(conj Tables Group)].
intros p k H;split.
- intros q l[I|(h & ix & Pt & Name & R & S)].
+ exact(Peer p k H q l I).
+ destruct(Window h ix Pt Name R q l S)as(_ & _ & _ & Clear);exact(Clear p k H).
- intros h ix Pt Name R q l S.
destruct(Carry p k H)as(_ & _ & _ & Kai).
destruct(Kai h ix Pt R Name p k q l(or_introl(conj eq_refl eq_refl))S);[now right|now left].
Qed.
End QbZm.

Module QbZn.
Import Qaz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QbR QT Qan Qdj Qcs QQA QJ Qcn QN QG QaA Qbn Qas QbC Qvv QfG Qaq Qcg Qad.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition YPg(ws bs a:word 64):=
(w2n ws+24<=w2n a /\w2n a+8<=w2n bs) \/YA bs 72 a.

Theorem YcS9 input ctxt s0 k out build ws bs pl rows n bo arr tx log buf
fence first packet stop nib(floor:N):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let lo:=N.max(w2n nib+64)(w2n YF)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YbG build ->
FLOOKUP(globals build)YaD=Some(ValWord nib) ->Yba start ws ->
w2n bs+80<=floor ->w2n bs+80<=w2n buf ->w2n bs<=w2n arr ->
w2n bs+80<=w2n(YE bs) ->lo<=w2n bs ->
(forall a,YPg ws bs a ->104<=w2n a /\w2n a+8<=floor) /\
(forall a,YPg ws bs a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\
(forall a,YPg ws bs a ->Yfx owns lo bs arr buf a).
Proof.
intros owns lo D start Out Here Nib(Sponge & _ & _ & w & K & Bound)Floor Buf Order Key Before.
rewrite(YkW input ctxt s0 k out build _ D Out Here)in Nib.
change(FLOOKUP(globals(YcA start))YaD=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as <-.
unfold lo in *;change(w2n YF)with 2701132496 in *.
unfold YPg,YA.
split;[intros a A;lia|split;[intros a A;left;lia|]].
intros a A;split;[lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;unfold Ybp;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbZn.

Module QbHJ.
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
Import Qc4 QbM QdJ Qjj QbW Qac QjG QN Qaq Qar Qad Qcb.
Import Qnw QNX Qrh QTK QU0 Qix QdU QqU QcH Qes Qd2 QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem history_scan_region(b:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor
packet bytes msg fence first owns p k ws item:
registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YI5 b dir ->YaA b ws item ->YV item p k ->
(88<=w2n p /\24<=k /\forall h,Yo b h ->w2n p+k<=w2n h) ->
(forall h,Yo b h ->Ydzh b h dir p k) ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>Ycr ps rs zs p k).
Proof.
intros(T & hp & parts & records & zones & old & fresh & ix & H & D & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Pkt & Heat) & IX)
Layout Live Seg(Low & Sz & High)Buff.
destruct(Yi5s b hp dir parts records zones p k ws item D Layout Live Seg
(Buff hp H)Low Sz(High hp H))as(New & Protected & Ret).
split;[exact T|exists hp,(Y8C parts p k),(Ysr b hp dir),(YcTE zones p k),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M & warm & W & Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd & Gap);split;[exact Rd|].
intros c l S;exact(Ret c l(Gap c l S)).
Qed.
End QbHJ.

Module QbZo.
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
Import Qc4 QcH QbM QdJ Qjj QbW Qac QjG QN Qaq Qar Qad Qcb.
Import Qyn QaRd Qeb QlV QfR Qb9 Qf3 Quz QD3 QgK Qnw QmF QaR Qi4 Qas QaA QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YcTy(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf
cell dir floor packet stop msg fence first fence0 len0 sources ws item:
Yj1 s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
Ykh s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YI5 s dir ->YaA s ws item ->
Yj1 s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0
(fun p k=>sources p k \/Ydz(Ydr arr)item p k).
Proof.
intros(Slab & Rt & _ & Kai) (w & q & _ & _ & Cache & Tables)
(hp & parts & records & zones & index & D & N & R & Gap)Live.
destruct(live_cache_unique s w q ws item Cache Live)as(-> & ->).
split;[exact Slab|split].
- pose proof(YhY s bs tx msg fence first _ _ Rt Tables)as Both.
refine(Yd8 s bs tx msg fence first _ _ Both _).
intros p k[O|[Source|(Seg & _)]].
+ left;now left.
+ left;now right.
+ right;right;now right.
- split;[intros p k a _ _;reflexivity|].
intros top ix Ptr Ready Name b len c k[[Source|(Seg & _)]|Buffer]I.
+ exact(Kai top ix Ptr Ready Name b len c k(or_introl Source)I).
+ assert(E:ix=index).
{ refine(Ya6 s top hp ix index(YaO s top ix Ready)
(YaO s hp index R)_);rewrite N in Name;now injection Name. }
subst ix;destruct(Gap _ _ Live c k(or_intror I)b len Seg)as[L|H];[now right|now left].
+ exact(Kai top ix Ptr Ready Name b len c k(or_intror Buffer)I).
Qed.
End QbZo.

Module Qa3n.
Import Base Classical.
Import words.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax QJp QJY Qcr Qdc QhO QbJ Qa3.
 
Definition membc(f:mlstring)(l:list mlstring):=existsb(fun g=>bool_decide(g=f))l.
Lemma Ygoa f l:membc f l=true ->In f l.
Proof. unfold membc;intros H;apply existsb_exists in H as(g & I & E);apply bool_decide_spec in E;subst;exact I. Qed.


Theorem YfgA mark outside(Closed:forallb(YaE mark outside)(functions guestAst)=true){F} root(start:state 64 F)(C:list funname)p s t:
code start=Yi ->
forallb(fun f=>membc f C)(Qcr.callees root)=true ->forallb(fun g=>forallb(fun f=>membc f C)(Qcr.callees(bodyof g)))C=true ->
forallb(separated mark outside)(subs root)=true ->forallb(fun g=>forallb(separated mark outside)(subs(bodyof g)))C=true ->
mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros Cst Cr Cc Sr Sc Mark A B.
assert(Croot:forall f,In f(Qcr.callees root) ->In f C).
{ intros f I;rewrite forallb_forall in Cr;exact(Ygoa _ _(Cr f I)). }
assert(Cclosed:forall g f,In g C ->In f(Qcr.callees(bodyof g)) ->In f C).
{ intros g f Ig If;rewrite forallb_forall in Cc;pose proof(Cc g Ig)as H;rewrite forallb_forall in H;exact(Ygoa _ _(H f If)). }
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(YaDn root start C Cst Croot Cclosed a u V)as[L|(g & Ig & Ia)].
- rewrite forallb_forall in Sr;exact(Sr a(Qcr.lreach_sub _ _ _ _ L)).
- rewrite forallb_forall in Sc;pose proof(Sc g Ig)as H;rewrite forallb_forall in H;exact(H a Ia). }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Mark;reflexivity).
exact(proj2(YaBa mark outside Closed _ _ _ _(YUO mark outside Closed _ _ _ _ Cst All A Live)Mark Cst _ _(YUO mark outside Closed _ _ _ _ Cst All B Live)Mark)).
Qed.
Definition Yc0h(p:prog 64):=match p with
|Dec k _(panLang.Load One(Op asm.Add[Var Global g;Const c])) (Seq(Assign Local x _)_)=>
bool_decide(k=strlit "outer")&&bool_decide(g=strlit "ts")&&bool_decide(c=n2w 32)&&bool_decide(x=strlit "cap") |_=>false end.
Definition YdJU f:=negb(existsb(fun n=>bool_decide(f=n))(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx"])).
Definition YcTT:=Eval vm_compute in call_closure 5000[] (Qcr.callees Ybk).
Example tail_unique_checks:
forallb(YaE Yc0h YdJU)(functions guestAst)=true /\
forallb(fun f=>membc f YcTT)(Qcr.callees Ybk)=true /\
forallb(fun g=>forallb(fun f=>membc f YcTT)(Qcr.callees(bodyof g)))YcTT=true /\
forallb(separated Yc0h YdJU)(subs Ybk)=true /\
forallb(fun g=>forallb(separated Yc0h YdJU)(subs(bodyof g)))YcTT=true /\
Yc0h YbX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YaLJ {F}(en u v:state 64 F):code en=Yi ->
reached Ybk en YbX u ->reached Ybk en YbX v ->u=v.
Proof.
destruct tail_unique_checks as(Closed & Cr & Cc & Sr & Sc & Mark).
intros Cst A B;exact(YfgA Yc0h YdJU Closed Ybk en YcTT _ u v Cst Cr Cc Sr Sc Mark A B).
Qed.

Import Qbk QbJT QaU.




 



Import Qcg Q2m Qg0 Qaa Qac QU.
 
End Qa3n.

Module QdHw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbTH QbYQ Qc4 Qzi Qix Qad Qd2 Qaq QjO Qem QqU QdU.
Import Qar Qa4 Qh6.
Open Scope N_scope.

Section Joint.
Context {F}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(packet:word 64)(bytes:N)(msg fence first:word 64)(owns:word 64->N->Prop).

Definition YbPm(regions:word 64->N->Prop):=
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>forall p l,regions p l ->Ycr ps rs zs p l).

Lemma YeCC(lefts rights:word 64->N->Prop):
YbPm lefts ->YbPm rights ->YbPm(fun p l=>lefts p l \/rights p l).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & Left) & IX)
(_ & h & b & t & y & _ & _ & _ & H & Dir & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & More) & _).
assert(h=hp)by(unfold Yo in A,H;rewrite A in H;now injection H);subst h.
pose proof(YciZ s hp dir parts b records t zones y D Dir)as Joint.
pose proof(Yci0 parts b records t zones y)as Both.
assert(Ret:forall p l,Ycr parts records zones p l ->
Ycr(joined_parts parts b)(Yayx records t)(Yaqz zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(Yayx records t),(Yaqz zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L & M & N0);split;[exact L|split].
+ intros ad[R _];exact(M ad R).
+ intros ad k p l[R _] [(q & i & Z & U & V)_];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+ intros p l[S|S];apply Both;[left;exact(Left p l S)|right;exact(More p l S)].
Qed.

 
Lemma Yk1B item(regions:word 64->N->Prop):
YbPm(fun _ _=>False) ->
(forall p l,regions p l ->YV item p l) ->
(forall p l,regions p l ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>Ycr ps rs zs p l)) ->
YbPm regions.
Proof.
intros Empty Sub Each.
assert(Weaken:forall P Q:word 64->N->Prop,YbPm P ->(forall p l,Q p l ->P p l) ->YbPm Q).
{ intros P Q(T & h & ps & rs & zs & old & fresh & ix & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & R & U & (Heat & More) & IX)Incl.
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l q;exact(More p l(Incl p l q))]|exact IX]. }
assert(One:forall b k,YbPm(fun p l=>regions p l /\(p=b /\l=k))).
{ intros b k;destruct(classic(regions b k))as[In|Out].
- destruct(Each b k In)as(T & h & ps & rs & zs & old & fresh & ix & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & R & U & (Heat & Gap) & IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l(_ & -> & ->);exact Gap]|exact IX].
- refine(Weaken _ _ Empty _);intros p l(G & -> & ->);exact(Out G). }
set(a:=table_arrays_at item).
set(cap:=YcT a).
refine(Weaken _ _(YeCC _ _(One(Yv item)88)
(YeCC _ _(One(array_keys a)((cap+1)*Qar.table_stride item))
(YeCC _ _(One(array_nodes a)((cap+1)*32)) (One(array_order a)((cap+1)*8)))))_).
intros p l R;destruct(Sub p l R)as[A|[A|[A|A]]];auto 6.
Qed.
End Joint.
End QdHw.

Module Qb4Y.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdL Qac Qad Qae.
Open Scope N_scope.


Import QaR Qad.
Import QTL QmF QmP.
Import Qyn QbrW QdHw Qzi Qix Qd2 QfR Qas Qar Qi4 QaRd QaA QbC.

Lemma YkaM {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
YZ s bs tx msg fence first owns ->
(forall p k,X p k ->YZ s bs tx msg fence first(fun b n=>owns b n \/ (b=p /\n=k))) ->
YZ s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt Each.
apply(Ya82 s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I p k c l T Seg.
destruct(Each p k T)as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
assert(E1:old=os).
{ apply(Yg8 s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yg8 s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yg8 s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)p k c l(or_intror(conj eq_refl eq_refl))Seg).
- intros b len O.
destruct(Each b len O)as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
destruct(Bounds b len(or_intror(conj eq_refl eq_refl)))as(L & K & E);split;[exact L|split;[exact K|]].
intros hp P;unfold Yo in H,P;rewrite H in P;injection P as <-;exact E.
Qed.

Theorem YcLJ {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X item(regions:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yld X s dir packet) ->
(forall p k,regions p k ->YV item p k) ->
(forall p k,regions p k ->Yj1 b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p /\l=k)) ->
YZ s bs tx msg fence first regions /\
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Yld X s dir packet h ps rs zs /\
forall p l,regions p l ->Ycr ps rs zs p l).
Proof.
intros owns Reg Sub Each;split.
- refine(Yd8 s bs tx msg fence first _ _
(YkaM s bs tx msg fence first owns regions(proj1 Reg)_) (fun p k R=>or_intror R)).
intros p k R;exact(proj1(proj2(Each p k R))).
- apply(YbEp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X regions Reg).
refine(Yk1B s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns item regions _ Sub _).
+ destruct Reg as(T & h & ps & rs & zs & old & fresh & ix & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & R & U & (Heat & _) & IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p k[]]|exact IX].
+ intros p k R;exact(proj1(Each p k R)).
Qed.
End Qb4Y.

Module QBG.
Import QP8.
Import QdM.
Import QBr.
Import QKY.
Import Qyo Qye QhX.
Import QAt Qvu Qg6 QXn QGa.
Import QabC QEO Qig Qah.
Import QU Qaq QaN.
Import QaT0 Qn8 Qf3 Qbl Qr1.
Import HostMemory.
Import Qag Qta QtB QdL QqH Qar.
Import QaFr QrX.
Import QqZ Qah2 Qr6 Qac QvN QHF.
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
Import QaA QcH QfR Quz QbR Qew Qas QhO Qd2 QT QbC Qan Qcl2 Qfn QJ4 QbZm Qa6 QlT Qyn Qcs Qai Qaf QJ Qcn QbW QgK QbZn QD3 Qnw QbHJ QbZo QLR Qo7 Qix Qaa QN QG Qaz QsV Qi4 QwS QqW Qcg QbJ Qad Qcb Qa3n.
Import Qb4Y QaR Qzi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition prior_account_transport(b mid:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first :=
forall p k,w2n buf+64<=w2n p ->
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p /\l=k) ->
Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p /\l=k).

Theorem history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed reserve original:word 64->N->Prop)
(Included:forall p k,original p k ->seed p k)
(HighSubset:forall p k,Ydz(Ydr arr)item p k ->reserve p k):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
YFj item original(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbG,b)=(None,final) ->
reached YbG b YbX mid ->
let High:=Ydz(Ydr arr)item in
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
account_snapshot b mid bs tx /\Ykj b mid tx /\
YbA mid msg /\YnK b mid tx /\
(YcB b bs ->YcB mid bs) /\
YnL b bs bo arr tx buf lo mid /\
(forall a,YA tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last) /\
(forall a,YPg ws bs a ->memory mid a=memory b a) /\
Yb0(Ydz(Ydr arr)item)b mid /\
(forall p k,Ydz(Ydr arr)item p k ->
Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p /\l=k)) /\
YZ mid bs tx msg fence first High /\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X /\Ydc mid bs tx buf arr msg owns X /\
exists hp0 outer sources hp old fresh warm,
Yo tailfin hp0 /\Yia tailfin tx hp0 outer sources /\
YhU tailfin hp0 sources(Ydu sources) /\
(forall w q,YaA en w q ->Yat(Ydu sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
Yf5 tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm /\
(forall row,List.In row sources ->Yas row=32 ->
Yat(YFn(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yia mid tx hp0 outer sources /\
((forall row,List.In row sources ->Yas row=32 ->w2n packet+96<=w2n(Yv row)) /\
Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence)
(Ydu sources) /\
Ybx mid msg /\
YhU mid hp0 sources(Ydu sources) /\
YhU mid hp0 sources X) /\
YgI mid ws bs pl(Ydr arr)High item /\
(forall p k,High p k ->YKS buf tx packet p k) /\
Y19(Ydr arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item /\
(88<=w2n pl ->(forall p k,High p k ->seed p k) ->
Y2a(Ydr arr)mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands(ReadEntry & ZoneEntry)LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site High.
assert(AtBuild:forall w q,YaA en w q ->YaA b w q).
{ intros w q Q;exact(Yqb en b w q Q(f_equal(@Yx HostMemory.HostMemory)Frame)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)(f_equal(@be 64 HostMemory.HostMemory)Frame)). }
assert(Owner:Ykh b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Entry as(w & q & Gaps & Placed & Cache & Group).
exists w,q;exact(conj Gaps(conj(YnS en b w bs Frame Placed)(conj(AtBuild w q Cache)
(Yui en b bs tx msg fence first _ Frame Group)))). }
pose proof(layout_same en b dir Frame ReadEntry)as Layout.
pose proof(Ycep en b dir Frame ZoneEntry)as Zones.
pose proof(AtBuild ws item LiveEntry)as Live.
pose proof(YcS7 bs buf item arr ltac:(unfold lo in L;change(w2n YF)with 2701132496 in L;lia)
Order(proj2(Bands ws item LiveEntry)))as Slabs.
destruct(YcS9 input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor
D Root(Yn _ _ _ _ _ _ Sys Build)Nib Work ltac:(lia)Before Order(proj1 Ord)L)as(Range & Selected & Words).
assert(C:code en=Yi)by exact(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys)).
assert(Walk:forall p k(pieces:word 64->N->Prop),
(forall c l,pieces c l ->c=p /\l=k /\w2n buf+64<=w2n c) ->
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces ->
(account_snapshot b mid bs tx /\Ykj b mid tx /\YbA mid msg /\YnK b mid tx /\
(YcB b bs ->YcB mid bs) /\YnL b bs bo arr tx buf lo mid /\
(forall a,YA tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last) /\
Tables mid /\forall a,YPg ws bs a ->memory mid a=memory b a) /\
Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Parts Seed.
destruct(window_handoff_interval reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(YPg ws bs)seed p k pieces D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Parts c l J)as(-> & -> & _);lia)
(fun c l J=>proj2(proj2(Parts c l J))) (fun _ _=>Warm)Seed Run)
as(y & Visit & (((AtMid & SepAt) & Desc & Keep) & Linked & _ & Next & Snapshot & StableB & CarryAt & TxAt) & _ & EndTail).
assert(y=mid)by exact(YaLJ en y mid C(Yn _ _ _ _ _ _ Build Visit)(Yn _ _ _ _ _ _ Build Site)).
subst y;split;[do 9(split;[assumption|]);exact Keep|exact Next]. }
split.
{ intros p k Above Seed;refine(proj2(Walk p k _ _ Seed)).
intros c l(-> & ->);auto. }
assert(One:forall p k(pieces:word 64->N->Prop),
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ ps rs zs=>Ycr ps rs zs p k) ->
(forall c l,pieces c l ->c=p /\l=k /\Ydz(Ydr arr)item c l /\w2n buf+64<=w2n c) ->
(account_snapshot b mid bs tx /\Ykj b mid tx /\YbA mid msg /\YnK b mid tx /\
(YcB b bs ->YcB mid bs) /\YnL b bs bo arr tx buf lo mid /\
(forall a,YA tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last) /\
Tables mid /\forall a,YPg ws bs a ->memory mid a=memory b a) /\
Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Slab Parts.
assert(Empty:Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun _ _=>False)).
{ split;[exact Slab|split].
- refine(Yd8 b bs tx msg fence first _ _(proj1 Slab)_);intros c l[H|[]];exact H.
- split;[intros c l a _ _;reflexivity|].
destruct Slab as(_ & hp & ps & rs & zs & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _ & Scratch & _).
intros top ix Ptr R N c l d j[Bad|Buf]Seg;[destruct Bad|].
assert(E:ix=index).
{ refine(Ya6 b top hp ix index(YaO b top ix R)
(YaO b hp index Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(Scratch c l d j Buf Seg). }
destruct(YcTy b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k _ ws item Empty Owner Layout Live)
as(_ & Rt & _ & Apart).
assert(Seed:Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ split;[exact Slab|split].
- refine(Yd8 b bs tx msg fence first _ _ Rt _).
intros c l[O|J];[now left|right;right;exact(proj1(proj2(proj2(Parts c l J))))].
- split;[intros c l a _ _;reflexivity|].
intros h r H R Name c l d j[J|Buf]Seg;refine(Apart h r H R Name c l d j _ Seg).
+ left;right;exact(proj1(proj2(proj2(Parts c l J)))).
+ now right. }
refine(Walk p k pieces _ Seed).
intros c l J;destruct(Parts c l J)as(-> & -> & _ & Above);auto. }
assert(LowKeep:account_snapshot b mid bs tx /\Ykj b mid tx /\YbA mid msg /\YnK b mid tx /\
(YcB b bs ->YcB mid bs) /\YnL b bs bo arr tx buf lo mid /\
(forall a,YA tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last) /\
Tables mid /\forall a,YPg ws bs a ->memory mid a=memory b a).
{ destruct Init as(X & _ & (R & _) & _).
destruct R as(T & hp & ps & rs & zs & old & fresh & ix & Facts).
refine(proj1(One packet(w2n stop-w2n packet) (fun _ _=>False)_ ltac:(intros c l[]))).
split;[exact T|exists hp,ps,rs,zs,old,fresh,ix].
destruct Facts as(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & ((Pkt & Heat) & _) & IX).
do 17(split;[assumption|]);exact(conj(conj(conj Pkt Heat)Pkt)IX).
}
destruct LowKeep as(StableB & Snapshot & SepAt & Desc & Linked & CarryAt & TxAt & EndTail & (Y & Ext & RegY & WorkY) & Keep).
do 9(split;[assumption|]).
assert(All:forall p k,Ydz(Ydr arr)item p k ->
Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p /\l=k)).
{ intros p k J;pose proof(Slabs p k J)as Above.
pose proof(YcKt b dir ws item Zones Live p k(proj1 J))as Buff.
destruct Init as(X & _ & (R & _) & _).
assert(Span:88<=w2n p /\24<=k /\forall h,Yo b h ->w2n p+k<=w2n h).
{ destruct Live as(h & H & _ & _ & BaseW & _ & _ & _ & Older & Ready).
pose proof(YHH b h item p k(YaO b h item Ready)(proj1 J))as B.
unfold sourceBase in BaseW;split;[lia|split;[lia|]].
intros top Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia. }
pose proof(QbHJ.history_scan_region b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns p k ws item
(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)Layout Live(proj1 J)Span Buff)as S.
refine(proj2(One p k(fun c l=>c=p /\l=k)S _)).
intros c l(-> & ->);auto. }
split.
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- split;[exact All|].
destruct(YcLJ b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Y item High
(proj1 RegY) (fun p l Q=>proj1 Q)All)as(Runtime & Together).
split;[exact Runtime|exists Y;refine(conj Ext(conj RegY(conj WorkY _)))].
destruct Iterator as(h0 & outer & sources & hp & old & fresh & warm & SeedParts & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Both).
pose proof(fun r I W=>proj2(Both r I W))as Sep.
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep _)))))))).
destruct(YcTq tailfin en b tx packet h0 outer sources Published Frame Dir Rows)as(DirB & RowsB).
pose proof(proj1(proj1 RegY))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsMid & _).
split;[exact(YKW b mid tx h0 outer sources DirB Snapshot TsMid)|].
split.
{ pose proof(fun r I W=>proj1(Both r I W))as Above;split;[exact Above|].
assert(Packet:YlH b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)).
{ destruct Init as(X & _ & ((T & h & ps & rs & zs & os & fs & ix & Facts) & _) & _).
exists h,ps,rs,zs,os,fs,ix.
destruct Facts as(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & ((Pkt & _) & _) & IX).
do 17(split;[assumption|]);exact(conj Pkt IX). }
destruct(YcTz tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 sources
SourcePub Look Rows Ptr Sep Above Size FitPacket Packet Limits Warm Frame)as(Inside & Seed).
pose proof SourcePub as((h & _ & _ & _ & H & _ & _ & _ & _ & MF & Fst & Limit & _) & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(window_handoff_sources reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(YPg ws bs)seed(w2n h0-w2n fence) (Ydu sources)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Inside c l J);lia)Warm ltac:(lia)Seed Run)
as(y & Visit & (_ & _ & OrderMid & Next & _) & _).
assert(y=mid)by exact(YaLJ en y mid C(Yn _ _ _ _ _ _ Build Visit)(Yn _ _ _ _ _ _ Build Site)).
subst y;refine(conj Next(conj OrderMid _)).
pose proof(proj1(proj2(proj2 Next)))as Saved.
specialize(RowsB ltac:(intros c l J;destruct(Inside c l J);unfold YS;lia)).
split.
- exact(proj2(YbfR b mid tx h0 outer sources _ DirB RowsB Snapshot TsMid(fun _ _ J=>J)Saved)).
- exact(proj2(YbfR b mid tx h0 outer sources Y DirB RowsB Snapshot TsMid
(fun p k Part=>Ext p k(Included p k(proj2(SeedParts p k)(or_intror Part))))Saved)). }
assert(PW:w2n pl+64<=w2n ws).
{ refine(Ya42 input ctxt s0 fuel lower out pl YbG b ws item D U P Root _ PLName
(Yn _ _ _ _ _ _ Sys Build)Live).
pose proof(YaH _ _ _ _(Yn _ _ _ _ _ _ Sys Build)).
pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct Owner as(w & q & _ & Place & Cache & Group).
destruct(live_cache_unique b ws item w q Live Cache)as(-> & ->).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
destruct(YcTx b ws item bs arr tx packet ltac:(unfold sourceBase in Msg;unfold lo in L;change(w2n YF)with 2701132496 in L;lia)
Order ltac:(lia)ltac:(lia)Live Place(proj1(Bands ws item LiveEntry)))as(Data & Out).
assert(MidData:YgI mid ws bs pl(Ydr arr)High item).
{ refine(YcS8 b mid ws bs pl(Ydr arr)High item Live
(YbN _ _ _ _ Site)(Qr1.reached_byte_order _ _ _ _ Site)_ _
(YcTg b ws bs _ pl _ _ item PW Live Data)).
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- intros a A1 A2;exact(Keep a(or_introl(conj A1 A2))). }
assert(Band:forall p k,High p k ->YKS buf tx packet p k).
{ refine(Yc7V bs arr buf tx packet(Ydr arr)item _(proj1(Bands ws item LiveEntry))Slabs).
unfold lo in L;change(w2n YF)with 2701132496 in L.
rewrite Yaau by lia;lia. }
refine(conj MidData(conj Band _)).
assert(Narrow:YwR mid dir buf tx High).
{ intros hp1 ix P1 G1 R1 c len S1.
destruct(proj1(proj2 RegY)hp1 ix P1 G1 R1 c len S1)as(A1 & B1 & C1 & D1).
exact(conj A1(conj B1(conj C1(fun p k J=>D1 p k(HighSubset p k J))))). }
pose proof(Yc71 b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ydr arr)Y sources item All Narrow
(fun p k J q len S=>Peer ws item LiveEntry q len p k S(proj1 J))Runtime Together)as Ready.
split;[exact Ready|].
intros PlLow SeedHigh.
refine(Yc77(Ydr arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
Y sources ws item PlLow _(fun p k J=>Ext p k(SeedHigh p k J))MidData Band Ready).
pose proof Live as(_ & _ & _ & _ & _ & Name & _).
pose proof(YN _ _ C _ _ Build)as Cb0.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YbG b _ _ Cb0 eq_refl Site)).
exact Name.
Qed.

Definition history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed:word 64->N->Prop) :=
history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed(Ydz(Ydr arr)item)seed
(fun _ _ J=>J)(fun _ _ J=>J).
End QBG.

Module QUD.
Import Q46.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbx QbM Qew QY QT Qah QU QZ Qdw QQ QtA Qai QJ Qac QRF QN Qaq Qar QG Qi4 QaPj Qabe Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QuY QcKo Qf3 QcH Quz Q8L.

Import QayU Qlq Q7N Qva QjG.

Definition Yc2C(z sys:S)bs(h:word 64) :=
exists bound dir,YaYo z bs dir bound /\w2n bound<=w2n h /\
YdE sys dir(YOb bound).

Lemma YfwB(s t:S)dir bound:
Yl t=Yl s ->YdE s dir(YOb bound) ->
YdE t dir(YOb bound).
Proof.
intros Frame(hp & ps & rs & zs & D & Keep).
exists hp,ps,rs,zs;split;[exact(Yty s t hp dir ps rs zs Frame D)|].
change(Ybco(Yl t)hp dir ps rs zs(YOb bound)).
rewrite Frame;exact Keep.
Qed.

 
Definition Yb0K(t:S)bs arr :=
exists ws item(z:S)h rows peers oldOwn oldTx(packet:word 64),
YaA t ws item /\
Yhn z h oldOwn bs oldTx arr rows peers /\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96 /\
(forall b k,Yyc bs item b k ->oldOwn b k) /\
(Ybhk z bs arr /\Yc2C z t bs h /\(forall later:word 64,w2n h<=w2n later ->Ys0 z h bs later rows peers)) /\
(forall hp,Yo t hp ->w2n h<=w2n hp) /\
w2n bs+80<=w2n packet /\memaddrs t=memaddrs z /\be t=be z /\
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory z a).

Lemma YeyY(s t:S)bs arr:
Yl t=Yl s ->Yb0K s bs arr ->Yb0K t bs arr.
Proof.
intros Frame(ws & item & z & h & rows & peers & oldOwn & oldTx & packet &
Live & Top & Prefix & Packet & More & (Old & (bound & dir & Front & Small & Reads) & Prior) & Floor & Low & Dom & Byte & Keep).
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:Yc2C z t bs h).
{ exists bound,dir;exact(conj Front(conj Small(YfwB s t dir bound Frame Reads))). }
refine(conj _(conj Top(conj Prefix(conj Packet(conj More(conj(conj Old(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- change(YaA(Yl t)ws item);now rewrite Frame.
- intros hp Ptr;apply Floor;change(Yo(Yl t)hp)in Ptr;now rewrite Frame in Ptr.
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)Dom).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Frame)Byte).
- intros a B N;exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Keep a B N)).
Qed.

Theorem YjCt(start s t:S)lower packet hp rv bs arr ws item:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->Yo s hp ->YsP hp ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n packet ->YaA s ws item ->YaA t ws item ->
(forall dir bound,YdE s dir(YOb bound) ->
YdE t dir(YOb bound)) ->
YcuC s bs arr packet ->Yb0K t bs arr.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Low Old New Transfer(w & q & Before & Packet).
destruct(live_cache_unique s ws item w q Old Before)as(-> & ->).
destruct Packet as(z & h & rows & peers & oldOwn & oldTx & Frame & Top & Prefix & Packet & More & Late & Prior).
destruct(YaLr start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)
as(stop & Ht & Al & Span & Dom & Byte & _ & Write).
pose proof(proj1 Top)as Hz.
change(Yo(Yl s)hp)in Ptr;rewrite Frame in Ptr;change(Yo z hp)in Ptr.
unfold Yo in Ptr,Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:Yc2C z t bs h).
{ destruct(proj2 Late)as(bound & dir & Front & Limit).
exists bound,dir;exact(conj Front(conj(Limit h Hz)
(Transfer dir bound(YfwB z s dir bound Frame(proj1 Front))))). }
refine(conj New(conj Top(conj Prefix(conj Packet(conj More(conj(conj Late(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- intros x Hx;unfold Yo in Ht,Hx;rewrite Ht in Hx;injection Hx as <-;lia.
- exact(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)).
- exact(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)Frame)).
- intros a B N;exact(eq_trans(Write a B N)(f_equal(fun x=>memory x a)Frame)).
Qed.
End QUD.

Module QbHK.
Import QaP2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qn8 Quz QbM Qvd QU QQ QJ QDZ QaR QN Qaq Qar QG QaA5 Qi4 QajU Qad Qa4 Qae QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Ybky {F}(initial s t:state 64 F)hp buf ret bs cut ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh true)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->
(forall p k,Ydz cut item p k ->YS buf 64 p k) ->
aligned 3 buf ->Ya s(strlit "kb")buf ->
YgI s ws bs pl cut X item ->YbR s hp ws item ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yas ix=60 ->Yay s hp ix ->
(forall b len,YV ix b len ->w2n bs<=w2n b /\ YS buf 64 b len) ->
Yat(YV ix)item ->
evaluate(Yhh true,s)=(Some(panSem.Return ret),t) ->
YgI t ws bs pl cut X item /\ (forall top,Yo t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T Clear Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88 /\len=w2n bs-88) \/Ydz cut item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J & _)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_ & _ & _ & _ & Start & _ & Str & R).
exact(YgU s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YS b n buf 64).
{ intros b n[(-> & ->)|J];[left;change(w2n(n2w 88:word 64))with 88;lia|].
destruct(Clear b n J);[now right|now left]. }
assert(Index:YCY s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J & _)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YCx _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YaHM hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YdEm initial(Yhh true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final & Keep).
split.
2:{ intros top Ptr;destruct Final as(q & Q & _ & Grow & _).
unfold Yo in Ptr,Q;rewrite Ptr in Q;injection Q as <-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW & Placed & Slot & Width & Older & Ready & Loc & High).
assert(Dz:YgI s ws bs pl cut Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Y82 s t ws bs pl cut Z item L D Byte Keep Early Dz)
as(_ & New & S1 & _ & _ & R1 & _).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.

Lemma Yc7Y {F}(s t:state 64 F)ws bs pl cut X item buf:
88<=w2n pl ->w2n bs<=w2n buf ->(forall p k,Ydz cut item p k ->YS buf 64 p k) ->
YgI s ws bs pl cut X item ->Ychm buf s t ->
YgI t ws bs pl cut X item.
Proof.
intros L A B Data(Dom & Byte & Words).
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & High).
refine(Yv1 t ws bs pl cut(Ydz cut item)X item _(fun b len J _=>High b len J)).
refine(Y82 s t ws bs pl cut _ item L Dom Byte _ _
(Yv1 s ws bs pl cut X(Ydz cut item)item Data(fun b len J _=>J))).
- intros b len a J C;specialize(B b len J);apply Words;unfold YS in B;unfold YA in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.
End QbHK.

Module QaP6.
Import Qd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QlV QcIv QbO5 QbG1 QaIS Q8L QbM Qas QX0 QbC QwY Qix Qh5 QTL QaR Qaq Qar QwS QajU Qad Qa4.
Open Scope N_scope.
Import alignment.

Import Qbnz Quz QaFr QabC Qn8 Q5q QbW QrX.

Definition YaRx {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item(Y:word 64->N->Prop):=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let both:=fun b len=>owns b len \/Y b len in
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv st)) /\Yas st=60 /\
(forall h,Yo s h ->Yay s h st) /\
YjX pl bs cut item /\Yat(YV st)item /\
(forall p k,Y p k ->w2n arr+128<=w2n p /\YS tx 72 p k /\YS msg 176 p k /\YS buf 64 p k) /\
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,Y p k ->Ycr ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s h ix ->Yat Y ix).

Definition Yaym {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item:=
YaRx cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(Y6s cut st item).

Theorem YbkD {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n msg+176<=w2n packet ->w2n bs<w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
Ykf s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
YjJ s bs tx buf arr ->YhnD s msg ->
YgI s ws bs pl cut X item ->
(forall p k,Ydz cut item p k ->YKS buf tx packet p k) ->
Y19 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
exists st,Yaym cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns Fit A B T(Base & _ & (Pair & _) & _)Prot Warm
(_ & _ & _ & _ & _ & _ & Loc & _)Band(Peer & Cache & Group).
set(High:=Ydz cut item).
assert(Gap:forall h st,Yo s h ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv st)) ->
Yay s h st ->w2n arr+128<=w2n(Yv st) ->Yat(YV st)item).
{ intros h st Ptr N Ready Low b len p k S J.
destruct(Loc p k J)as[(_ & Stop)|Upper].
- pose proof(YQV s h st Ready b len S);right;lia.
- apply(proj1(Peer p k(conj J Upper))b len);right;exists h,st;auto. }
assert(Index:forall h ix,Yo s h ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->Yat High ix).
{ intros h ix Ptr N Ready p k b len J I.
destruct(proj2(Peer p k J)h ix Ptr N Ready b len I);[now right|now left]. }
destruct Group as(Runtime & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & (_ & st & Named & Size & Live & Cover) & Far) & Last).
destruct(Prot h os fs st H Bl Tr(fun q I=>proj1(proj1 G q I))Named Live)as(Low & Away & Buf).
destruct(Warm h st H Named Live)as(Msg & Rows).
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _).
exists st;refine(conj Named(conj Size(conj _(conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold Yo in H,P;rewrite H in P;injection P as <-;exact Live.
- intros p k[J|J].
2:{ destruct(Yk0E buf tx msg packet p k ltac:(lia)Fit(Band p k J))as(Tx & Message & Buffer & _).
split;[pose proof(proj1(Band p k J));lia|exact(conj Tx(conj Message Buffer))]. }
pose proof(YQV s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+ assert(Ext:YZ s bs tx msg fence first(fun b n=>owns b n \/YV st b n)).
{ refine(Ya82 s bs tx msg fence first owns(YV st)Runtime _ _).
* intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold Yo in H,P;rewrite H in P;now injection P);subst hp.
apply YCx;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx(fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L))))Named Live)as(_ & Peers & _).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
* intros b len I;destruct Live as(BaseSt & _ & Str & C);pose proof(YgU s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold Yo in H,P;rewrite H in P;injection P as <-;lia]]. }
refine(Yd4 s bs tx msg fence first _ _ _(Yp6 s bs tx msg fence first _ High Ext Cache)).
intros b len[I|[I|I]];[left;now left|left;now right|now right].
+ exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
* intros p k[J|J];[exact(Cover p k J)|exact(Far p k J)].
* intros q N S p k b len[J|J]I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold YS in *;lia.
Qed.
End QaP6.

Module QbAz.
Import QaP6 QaFr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn8 Quz Q5q QbM Qas Qd2 QbC QavT QwY Qzi Qix QaR Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QbrW QPc QfR QK0 QrX QaRd QF9 Qyn.

Import QaIS QbW Qcb.

 
Lemma Yc5I {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)X sources item st:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ykf s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yaym cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
(forall p k,Ydz cut item p k ->forall q l,Ydu sources q l ->YS q l p k) ->
Y19 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Reg & _) (Name & _ & Ready & _ & Apart & _ & Rt & hp & parts & records & zones & old & fresh & index &
H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX)Peer.
split.
- intros p k High;split.
+ intros q l[S|(h & r & Ptr & N0 & Rd & Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(Ya6 s h h r st(YaO s h r Rd)
(YaO s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+ intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+ exact(Yd8 s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+ apply(YbEp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End QbAz.

Module QbAA.
Import Qi4.
Import QaP6 Qbny.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QaIS QcIt Qbb QcjK QON Qas QY QT Qah QU QbC QZ QAH QQ Qbn Qaq Qar Ql2 Qazk QaO Qad Qa4.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).

Theorem YcAz {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(pieces:word 64->N->Prop):
(forall p k,Y6s cut st item p k ->pieces p k) ->mapped s ->
YaRx cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
YaRx cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces.
Proof.
intros Incl M(Named & Size & Live & Loc & Gap & Order & Both)Early Late Gl Dom Byte Words.
set(base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yat pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(YeY6 s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt & Rest).
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold Yo in H;rewrite Gl in H.
destruct(Live h H)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
refine(Yfr s t h h _ _ _(table_lanes st)_ R(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J[L U];apply Words;destruct(Order b len(Incl b len(or_introl J)))as(_ & _ & _ & Of);unfold YS in Of;lia.
Qed.





Lemma Ye49 {F}(s t:state 64 F)(bs cut buf:word 64)item:
w2n bs<=w2n buf ->(forall b len,YV item b len ->w2n cut+176<=w2n b ->YS buf 64 b len) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_words s t bs cut item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _(conj _ _)))).
- intros;apply Keep;lia.
- intros b len a Seg L C;specialize(B b len Seg L);apply Keep;unfold YA in C;unfold YS in B;lia.
- intros h top P Q;unfold Yo in *;rewrite G,P in Q;now injection Q as <-.
Qed.

Theorem Yk2n {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret(pieces:word 64->N->Prop):
(forall p k,Y6s cut st item p k ->pieces p k) ->mapped s ->
YaRx cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->
Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->YhJ s aw key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YaRx cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces /\
scan_words s t bs cut item /\Yb0 pieces s t.
Proof.
intros Incl M(Named & Size & Live & Loc & Gap & Order & Both)D S I Tk K V Run.
set(base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yat pieces).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
assert(Q:Yaqg s tx YaC both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(YdQY s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaC tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt & Rest) & Keep).
split.
2:{ split;[|intros p k a J C;exact(Keep p k a(or_intror J)C)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(conj Dom(conj Byte(conj _(conj _ _)))).
- intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;left;left;left;do 5 right;auto.
+ unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(Incl b len(or_intror(conj J H))))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0 & _ & _ & _ & Ptr & A & Lim & _).
assert(h0=h)by(unfold Yo in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(Yoy s t h ret M P A Lim Run)as(_ & u & Pu & _ & Grow & _).
unfold Yo in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as <-. }
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(Yao _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h & _ & _ & _ & Ptr & A & Lim & _).
destruct(Yoy s t h ret M Ptr A Lim Run)as(_ & h0 & P & _ & Grow & Cap).
assert(h0=top)by(unfold Yo in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yfr s t h top _ _ _(table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(Incl b len(or_introl J)))WordAt).
Qed.
End QbAA.

Module QccF.
Import Qi4 QaIS.
Import QaP6 QbAA.
Import Qad.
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
Import QaA QcH Qb3N Qas QT Qah QU QbC QapK QQ QKs Qab QXN QJ Qac QUI Qes Qaq Qa3 Qmd Qb3h QcX.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.


Import QcjI QcjJ Q3n Qew Qbn QZ ProtectedGlobal QaQ4.

Import QcuF QcuG QbzU QlY Qbm Qbb QY Qar.
Import Qbny QaIS QcIu Qvd Qh5 QaR.
Theorem YgTO {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>YaRx cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item /\Yb0 pieces s u in
(forall p k,Y6s cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YmU s tx addr ->Reserve s ->
reached index_body s Yck y ->Cache y.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,Yo u h).
{ intros u(_ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & _ & _ & _ & H & _);eauto. }
assert(High:forall b len,YV item b len ->w2n cut+176<=w2n b ->YS buf 64 b len).
{ destruct R0 as(_ & _ & _ & _ & _ & Order & _).
intros b len S L;exact(proj2(proj2(proj2(Order b len(Incl b len(or_intror(conj S L))))))). }
assert(C:Cache s).
{ split;[exact R0|split;[|intros p k a J C0;reflexivity];exact(Ye49 s s bs cut buf item ltac:(lia)High eq_refl eq_refl eq_refl(fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a ->
(forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma(Ra & Wa & Ka)G D B W;split.
- exact(YcAz cut a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl Ma Ra Before After G D B W).
- split.
2:{ intros p k z J C0;rewrite <- (Ka p k z J C0);apply W.
destruct Ra as(_ & _ & _ & _ & _ & Order & _).
destruct(Order p k J)as(_ & _ & _ & Apart).
unfold YS in Apart;unfold YA in C0;lia. }
exact(scan_words_trans s a b bs cut item(Ptr a Ra)Wa(Ye49 a b bs cut buf item ltac:(lia)High G D B W)). }
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Ye4Z s y addr(proj1 M)Key At)as(x & en & fin & rv & L & Entry & Addr & Run & Exit).
assert(Base:forall u,Cache u ->YZ u bs tx msg fence first owns).
{ intros u((_ & _ & _ & _ & _ & _ & R & _) & _).
exact(Yd4 u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u /\YmU u tx addr /\Cache u).
assert(Px:P x).
{ refine(Yc74 s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma & Ia & Ca).
refine(conj _(conj(YaOG a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_ & Ia & Ca).
destruct(YKu a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(YbyK a b bs tx msg fence first owns buf addr(Base a Ca)Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YP _ _ _ _ Ev Ma)(conj Ib
(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx & I & Cached).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y(YP _ _ _ _ Run Me)Exit).
pose proof(Base en Ce)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg en bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj en fin bs(Yv q)rv(proj1 Me)Bs Slot Run)as(u & z & ret & key & Eu & Ez & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YP _ _ _ _ Body Mu)Ez).
destruct(YaOG x u tx addr(eq_trans Eu Entry)I)as(aw & Cell & Index).
assert(D:Yj u bs 72=Word(Yv q))by(change(Yj(Yl u)bs 72=Word(Yv q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru & Wu & Ku).
destruct(Yk2n cut u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yv q)aw addr ret
pieces Incl Mu Ru D Cell Index T K V Body)as(Rz & Wz & Kz).
refine(conj Rz(conj(scan_words_trans s u z bs cut item(Ptr u Ru)Wu Wz)_)).
intros p k a J C0;exact(eq_trans(Kz p k a J C0)(Ku p k a J C0)).
Qed.

Theorem Yc5M {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>Yaym cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item in
mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YmU s tx addr ->Reserve s ->
reached index_body s Yck y ->Cache y.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(YgTO cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_(fun _ _ J=>J)M Key KB Before After Ix R0 At)as(R & W & _).
exact(conj R W).
Qed.
End QccF.

Module QbHL.
Import Qi4 QccF.
Import QaP6 QbAA.
Import Qad.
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
Import QaA QcH Qb3N Qas QT Qah QU QbC QapK QQ QKs Qab QXN QJ Qac QUI Qes Qaq Qa3 Qmd Qb3h QcX.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.


Import QcjI QcjJ Q3n Qew Qbn QZ ProtectedGlobal QaQ4.

Import QcuF QcuG QbzU QlY Qbm Qbb QY Qar.
Import Qbny QaIS QcIu Qvd Qh5 QaR.
Theorem Ycy4 {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>YaRx cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item /\Yb0 pieces s u in
(forall p k,Y6s cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YmU s tx addr ->Reserve s ->
reached index_body s(Yhh true)y ->
Cache y \/ exists before last v,reached index_body s Yck before /\Cache before /\
evaluate(Yck,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
destruct(Yg1h s y addr(proj1 M)Key At)as(x & L & Cases).
destruct Cases as[E|(en & fin & before & last & rv & v & Entry & Addr & Run & Exit & At0 & Ev & E)].
2:{ right;exists before,last,v;refine(conj At0(conj _(conj Ev E))).
exact(YgTO cut s before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
pieces Incl M Key KB Before After Ix R0 At0). }
left.
pose(P:=fun u:state 64 F=>globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\
forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory u a=memory s a).
assert(Py:P y).
{ change(P(Yl y));rewrite E;change(P x).
refine(Yc74 s x buf P M KB _ _ _ L).
- intros a b Frame Pa;change(P(Yl b));rewrite Frame;exact Pa.
- intros p a b Piece Ma K Ev(G & D & B & W).
destruct(YKu a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
refine(conj Loc(conj _(conj(eq_trans Dom D)(conj(eq_trans Byte B)_)))).
+ rewrite <- G;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+ intros z J;exact(eq_trans(Words z J)(W z J)).
- unfold P;repeat split;intros;reflexivity. }
destruct Py as(G & D & B & W).
split;[exact(YcAz cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl M R0 Before After G D B W)|].
destruct R0 as(_ & _ & _ & _ & _ & Order & _).
split.
- refine(Ye49 s y bs cut buf item ltac:(lia)_ G D B W).
intros p k S L0;exact(proj2(proj2(proj2(Order p k(Incl p k(or_intror(conj S L0))))))).
- intros p k z J C;apply W;destruct(Order p k J)as(_ & _ & _ & Apart).
unfold YS in Apart;unfold YA in C;lia.
Qed.

Theorem Yc5P {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>Yaym cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item in
mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YmU s tx addr ->Reserve s ->
reached index_body s(Yhh true)y ->
Cache y \/ exists before last v,reached index_body s Yck before /\Cache before /\
evaluate(Yck,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(Ycy4 cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_(fun _ _ J=>J)M Key KB Before After Ix R0 At)as[(R & W & _)|(u & z & v & A & (R & W & _) & Run & E)].
- left;exact(conj R W).
- right;exists u,z,v;exact(conj A(conj(conj R W)(conj Run E))).
Qed.
End QbHL.

Module Qa7s.
Import QaP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qa9M Q8L QbM Qas QdU Qd2 QdJ QbC QbW Qix Qh5 QmF Qbf Qaq Qar Qi4 QajU Qad Qcb.
Open Scope N_scope.
Import alignment.

Import QaIS Qba8 QDZ.
Theorem YgTQ {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop):
(forall p k,Y6s cut st item p k ->Y p k) ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
YaRx cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YahG s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(Ya8s s dir X Y) /\YCY s h buf X /\Yat X item /\Yat(YV st)item).
Proof.
intros Subset L PL B O A K F0 H(Named & Size & Live & Loc & Gap & Order & Runtime & hp & parts & records & zones & old & fresh & index &
Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Shield & Clear) & Last).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns.
pose proof(Yd4 s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top & os & fs & ws & P & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
set(X:=YbyG s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->YS b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low & Tx0 & Msg & Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold YS in *;lia.
- destruct(Shield p k J)as(Cov & Rec & Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YA7 s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YS in *;lia.
- pose proof(Clear ix N R p k b len J I);unfold YS in *;lia.
- assert(oo=os)by(apply(Yg8 s h h bs _ _ _ B0 Block);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yg8 s h h tx _ _ _ T0 Tx);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(Yg8 s h h msg _ _ _ W0 Warm);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YS in *;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(Subset p k(or_introl Seg)))|exact(proj2(proj2(proj2(Order p k(Subset p k(or_introl Seg)))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP & EndP)|High].
+ assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya6 s h h index ix(YaO s h index Ready)(YaO s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold YS;lia.
* pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yun s h dir parts records zones floor Cat Floor b len D);right;lia.
* pose proof(YQV s h index R b len I);right;lia.
* pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq & _ & Wq & Rq).
pose proof(Ycu s h _ _ _ _ Rq Bq Wq b len S).
unfold YS in *;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+ exact(Disjoint b len p k C(Subset p k(or_intror(conj Seg High)))).
Qed.

Theorem YaxZ {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
Yaym cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y6s cut st item in
YahG s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(Ya8s s dir X Y) /\YCY s h buf X /\Yat X item /\Yat(YV st)item).
Proof.
exact(YgTQ cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y6s cut st item)(fun _ _ J=>J)).
Qed.

Lemma YdR7 {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop):
(forall p k,Y6s cut st item p k ->Y p k) ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
YaRx cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->
exists X,YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(Ya8s s dir X Y) /\
YCY s h buf X /\Yat X item /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\w2n pl<=w2n b /\YS b len buf 64) /\
Yje s bs tx msg owns X /\
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros Subset owns L PL B O A K F0 H R.
destruct(Ycao s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H
(YgTQ cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y Subset L PL B O A K F0 H R))
as(X & (Reg & Live & Gap & _) & Bounds & Cover & _ & Ic & _).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End Qa7s.

Module QccG.
Import Quz.
Import Qix.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QjB Q8L Qbb QbM Qas QY QavT QbW QgA QmF Q9o Qac0 Qaq Qar Qaz QbwZ Qba1 QaO.
Import QaP6 QaFr QbAz QEO QabC Qad QaR.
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
Import QaA Qn8 Qbui QbpJ Q5q QE4 Qbnz QbpL Qew Qas Qyv QT Q6F QU QbC Qan Qagz QwY QapK Qa6 Qai QJ QbW QN QG QsV QwS QrX Qcb QdZ QcX.
Import Qa7s QbG1 Qa9M.
Open Scope N_scope.

Theorem Yc8f {F}(cut:word 64)(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item r st:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ydc en bs tx buf arr msg owns X ->
Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
Yo en hp ->YnP en hp bo bo bs r ->
YgI en ws bs pl cut X item ->
Y19 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
(forall p k,Ydz cut item p k ->YKS buf tx packet p k) ->
Yaym cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
YdU9 en hp bs tx arr buf msg dir packet X(YuO en sources)r item.
Proof.
intros owns Work(Lo & Hi)End L PL B0 O Floor Buf Tx0 H Ret
(_ & _ & _ & _ & _ & _ & Loc & Owned) (HighPeer & _ & Group)Bands Res.
assert(Reg:YdB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Ychl en bs dir packet X item)).
{ destruct Group as(Runtime & h & ps & rs & zs & os & fs & ix & P & D & Bl & Tr & G & Strong & Sep & Name & Width & Low & Ready & Apart & Scratch & Safe & Fl & Bound & Regions & (Heat & Own & Far) & Last).
split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Own|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_ & E)|U];[now left|right].
exact(conj(Owned p k(conj J U))(Far p k(conj J U))). }
pose proof(YfyO en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia)Floor ltac:(lia)H Ret)as Private.
pose proof(YaxZ cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B0 O Buf Tx0 ltac:(lia)H Res)
as((h & os & fs & warm & Ptr0 & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _) & top & ps & rs & zs & os0 & fs0 & ix & P & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready0 & _ & _ & _ & _ & _ & _ & (_ & Protect) & _).
assert(h=hp)by(unfold Yo in Ptr0,H;rewrite H in Ptr0;now injection Ptr0);subst hp.
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
destruct(Protect ix Name Ready0)as(_ & _ & Away & _).
destruct Ret as(_ & (_ & Field) & _ & _ & _ & R & _).
destruct Res as(_ & _ & _ & _ & _ & Order & _).
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n buf+64 ->
forall p k,YV item p k ->YS b len p k).
{ intros b len L0 U p k Seg;destruct(Loc p k Seg)as[(_ & E)|High];[right;lia|].
pose proof(proj1(Bands p k(conj Seg High)));left;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->Yat(YV q)item).
{ intros q I b len p k S J;apply(Away b len p k);[do 7 right;exists os,fs,warm,q;exact(conj Bl(conj Tr(conj Wa(conj Gr(conj I S)))))|exact J]. }
right.
split.
{ destruct(YCD _ _ _ 6%nat YaC Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(Yj en bs 72=Word(Yv q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(Ya6 en h h q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(YCx _ _(Rows r I)). }
split;[intros b len p k(-> & ->)J;apply Band;[lia|lia|exact J]|split].
- intros b len p k[Peer|(h0 & q & Ready & Slot & Seg)]Piece.
+ destruct(YdZO en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & -> & -> & _)]]]];try solve[apply Band;[lia|lia|exact Piece]].
* apply(Away _ _ p k);[right;left;auto|exact Piece].
* apply(Away _ _ p k);[right;right;left;auto|exact Piece].
* apply(Away _ _ p k);[do 6 right;left;left;auto|exact Piece].
* apply(Rows q I _ _ p k);[left;auto|exact Piece].
+ destruct(YCD _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & _)).
change(Yj en tx 32=Word(Yv src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya6 en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- split;[|exact Private].
intros b len Lower[Scope|[(-> & ->)|(h0 & old & r72 & fresh & Ptr & B & B72 & T & Rd & Keep)]]p k Piece.
+ destruct(Loc p k Piece)as[(_ & E)|U];[right;lia|exact(proj1(HighPeer p k(conj Piece U))b len Scope)].
+ apply Band;[lia|unfold Yc5;lia|exact Piece].
+ assert(E:old++[r72]=os).
{ refine(Yg8 en h0 h bs(block_rows++[YaC]) (old++[r72])os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(Yg8 en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q & I & Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
1:apply(Away _ _ p k);[right;left;auto|exact Piece].
refine(Rows q _ b len p k Seg Piece).
rewrite <-E,<-G;repeat rewrite in_app_iff in *;tauto.
Qed.
End QccG.

Module Qa5Y.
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
Import Qc4 QaA QbpK QbjU Qn8 QbYq Quz QbO5 QaP2 QbDA Qa9M QbzX QbzY Qbui Qbw2 QPc QbpJ Qb3P QbzU Qbim Q5q QE4 QOK Qb3O QaIS QbDE Qbnz QbDC QbDB Qbug QbDD Qbny QbgF QbpL Qbb QbM Qvd Qeb Qew Qas Qyv QhO QY QT Qah Q6F QU QblM QdJ Qau QbC Qan Qaj Qagz QavT QwY QapK Qba Qlj QQ QasJ Qa6 Qcs Qab Qai Qth QXN QJ QaW Qcn Qac QbW QbHK QabC QbAz QbHL QaP6 QbAA QEO QaFr QIq Qes Qix Q9o Qaa QDZ QOr Qbf QaG Qac0 QaR QN Qaq Qar QG Qmd Qaz QsV QaUy QaAi Qaqr Qi4 QwS QajU QrX Qamo QfG Qad Qa4 Qcd Qcb QdZ Qae QcX.
Import QccG QccF Qa7s QaW3.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation index_body := (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yk1v(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
Ydc en bs tx buf arr msg(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr /\YmU en tx addr) ->
YjJ en bs tx buf arr ->Ylr en bs bo buf(Ydu sources) ->
Ykf en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
Yl6 en msg ->YgI en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,Ydz cut item p len ->YKS buf tx packet p len) ->
Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Y19 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
YbCO start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgB pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr & Key & ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YbRp input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End & Work).
destruct(YbkD cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st & Res).
pose proof(Yv1 en ws bs pl cut X(Ydz cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet /\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbR en hp ws item).
{ refine(YVa en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(Yc8f cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st
Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
assert(Marked:forall u,reached index_body en Yck u ->
exists h,Yo u h /\YbR u h ws item /\
YahG u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yat Y item)).
{ intros u Hit.
destruct(Yc5M cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru & Words).
pose proof Ru as(_ & _ & _ & _ & _ & _ & (h & _ & _ & _ & Ptr & _) & _).
exists h;split;[exact Ptr|split].
- refine(proj2(YaZR en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yam _ _(proj1 decoder_keeps_ws)index_body en Yck u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(YaxZ cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)
as(Runtime & top & ps & rs & zs & os & fs & ix & P & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & R & Apart & Scratch & Safe0 & Fl & Bound & Reg & (Heat & Protect) & Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q N Q;exact(proj1(proj2(proj2(Protect q N Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YF)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top & Ptr & Ready & Regions).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
destruct(Ycao u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu Regions)
as(Y & Away & Bounds & Look & RC & Ix & Early).
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(YjS input ctxt s0 k sys Yck u D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top & os & fs & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YFb input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(Yc5P cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)
as[(Here & _)|(before & last & v & Seen & (Before & _) & Run & Exit)].
+ destruct(Ycao u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu
(YaxZ cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here))
as(Y & (_ & Live & _) & Bounds & Look & RC & Ix & Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+ destruct(Marked before Seen)as(top & Ptr & Ready & _).
destruct(Ycao before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Ptr
(YaxZ cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before))
as(Y & (_ & Live & Away & Gap) & Bounds & Look & RC & Ix & Early).
destruct Before as(Named & Size & St & Loc & _ & Order & (hp0 & _ & _ & _ & P & Al & Lim & Bt & Tf & Fm & Mf & Fh & _) & _).
assert(hp0=top)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,YaDX before top Y b len ->Y b len \/YV st b len).
{ intros b len[C|(q & Nq & Rq & S)];[now left|right].
assert(st=q)by(apply(Ya6 before top top st q(YaO before top st St)(YaO before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(YjS input ctxt s0 k sys Yck before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YF)with 2701132496 in Front;lia).
exists Y;refine(YcHq input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(YgB pl bo)
D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
* split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
* intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base & _ & Str & R).
pose proof(YgU before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
* refine(YFb input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
* rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h & Hu & Ready & Runtime & top & ps & rs & zs & os & fs & ix & Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & R & Apart & Scratch & Safe0 & Fl & Bound & Reg & (Heat & Protect) & Last).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top & os0 & fs0 & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
refine(YFb input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _
(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yb9d u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Qa5Y.

Module Qa8K.
Import QaP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qa9M Q8L QbM Qas QdU Qd2 QdJ QbC QbW Qix Qh5 QmF Qbf Qaq Qar Qi4 QajU Qad Qcb.
Open Scope N_scope.
Import alignment.

Import QaIS Qba8 QDZ.
Import Qa7s.

Definition YOJ(cut:word 64)st item(extra:word 64->N->Prop)p k :=
Y6s cut st item p k \/extra p k.

 
Definition YbaR {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra :=
YaRx cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(YOJ cut st item extra) /\
Yat extra st /\Yat extra item /\
(forall p k,extra p k ->w2n buf+64<=w2n p /\w2n p+k<=w2n tx).

Lemma YhoJ {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YOJ cut st item extra in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
YbaR cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
exists X:word 64->N->Prop,(forall p k,extra p k ->X p k) /\YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(Ya8s s dir X Y) /\
YCY s h buf X /\Yat X item /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\w2n pl<=w2n b /\YS b len buf 64) /\
Yje s bs tx msg owns X /\
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H(Res & St & Cache & Band).
destruct(YdR7 cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y
(fun _ _ J=>or_introl J)L PL B O A K F0 H Res)
as(X & (Rt & hp & parts & records & zones & old & fresh & index & Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Read & Shield) & Last) & (r & Named & Size & Live & Gap) & Away & Bounds & Cover & Ic).
destruct Res as(Nst & _ & Sready & _).
assert(r=st).
{ refine(Ya6 s h h r st(YaO _ _ _ Live)
(YaO _ _ _(Sready h H))_);rewrite Nst in Named;now injection Named. }
subst r.
exists(fun p k=>X p k \/extra p k).
split;[intros;now right|split].
- split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros p k J;left;exact(Read p k J)|exact Shield].
- split.
{ exists st;refine(conj Nst(conj Size(conj Live _))).
intros p k c l[[J|J]|J]S;[exact(Gap p k c l(or_introl J)S)|exact(St p k c l J S)|exact(Gap p k c l(or_intror J)S)]. }
split;[intros p k c l[J|J];[exact(Away p k c l J)|exact(Cache p k c l J)]|split].
+ intros p k[J|J];[exact(Bounds p k J)|].
destruct Rt as(top & _ & _ & _ & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
assert(top=h)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
specialize(Fits p k(or_intror(or_intror J)));specialize(Band p k J).
repeat split;try lia;right;lia.
+ split.
* intros h0 os fs ws P V T W Gr a Cell.
destruct(Cover h0 os fs ws P V T W Gr a Cell)as(p & k & J & C).
exists p,k;exact(conj(or_introl J)C).
* intros ix N R p k J;left;exact(Ic ix N R p k J).
Qed.
End Qa8K.

Module QbPO.
Import Qa8K.
Import QaP6 Qa7s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn8 Quz Q5q QbM Qas Qd2 QbC QavT QwY Qzi Qix QaR Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QbrW QPc QfR QK0 QrX QaRd QF9 Qyn.

Import QcbQ QcbR QaSs QdJ QaIS Qi4 QDZ Qae QQ Qbwm Qa4 Qcb QbW.
Import list.

Import Qba8 QbHd QbN0 Qvd Qab QU Qaa Qeb QG QJ Qah QaBD Q6F QcX.
Import SourceSemantics.
Open Scope N_scope.

Theorem YhoB {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)h ws st item ret extra:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh true)s ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->
YbaR cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
YbR s h ws item ->
evaluate(Yhh true,s)=(Some(panSem.Return ret),t) ->
exists next,YbaR cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra /\Yb0 extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(YhoJ cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(X & Adds & Reg & (ix & Name & Width & R & Gap) & _ & Bounds & Cover & Ic).
destruct Res as((Nst & Size & Live & Loc & Apart & Order & _) & St & CacheGap & Band).
assert(ix=st)by(apply(Ya6 s h h ix st(YaO s h ix R)(YaO s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp & _ & _ & _ & H0 & Al & Max & _ & Tx & FM & MF & FH & _).
assert(hp=h)by(unfold Yo in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:Yast st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(YcvI initial(Yhh true)s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))
ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)
as((top & next & Ptr & Atop & Span & Named & SizeN & Ready & NextGap & Addr & Orig) & Kept).
assert(Origin:forall p k,YV next p k ->YV st p k \/
(88<=w2n p /\24<=k /\w2n h<=w2n p /\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(YaYH s t h top(YV st)st next H Ptr Ready Addr Orig
(fun _ _ S=>S)p k Seg)as[J|(J & Wide & From & To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[|intros p k a J C;exact(Kept p k a(Adds p k J)C)].
split.
2:{ split;[|exact(conj CacheGap Band)].
intros p k a l J S;exact(NextGap p k a l(or_introl(Adds p k J))S). }
split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yo in P,Ptr;rewrite Ptr in P;injection P as <-;exact Ready.
- split;[exact Loc|split].
+ intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
* exact(Apart p k q l J S).
* destruct Cache as(_ & _ & _ & _ & Rd);right;exact(N.le_trans _ _ _(Yb71 s h item Rd q l S)Fresh).
+ split.
* intros p k[[Seg|J]|J];[|exact(Order p k(or_introl(or_intror J)))|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
-- exact(Order p k(or_introl(or_introl J))).
-- unfold YS;lia.
* destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(Ya8t s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X
(YOJ cut st item extra)(YOJ cut next item extra)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof QaBD.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End QbPO.

Module QbHM.
Import Qa8K.
Import QaP6 Qa7s.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QbpK QbM Qvd Qas QcA QT Qah Qau QbC Qan Qaj QfE QQ Qcs Qab Qai QXN Qao QJ Qac Qcm Qaa Qaq Qar QG Qanc QaRN Qamo Qad Qae.
Open Scope N_scope.

Import QaUy Qcn Qazk QbKp Qn8 Quz QaZ5 Q6F Qa4 Q8L QcX.

Import QbHd Qba8 QaIS QaP2 Qbim QbjU Qi4.

Theorem YlLc(cut:word 64)input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Yba start ws ->YbR s hp ws item ->
YgI s ws bs pl cut X item ->
YbaR cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
YbaR cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra /\
YbR t top ws next /\YgI t ws bs pl cut(Ygy s t X)next /\Yb0 extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in SB;lia).
destruct(YhoJ cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(Y & Adds & Reg & _ & Away & Bounds & Cover & Ic).
destruct Res as((Named & Size & Live & Loc & Gap & Order & _) & St & CacheGap & Band).
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & Tx & FM & MF & FH & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yv1 s ws bs pl cut X(Ydz cut item)item Data(fun p l J _=>J))as Exact.
destruct(YdVk input ctxt s0 k sys s t bs pl cut hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)
ltac:(intros p l J;pose proof(proj1(Order p l(or_introl(or_introl J))));lia)
Work Ready Exact Gap Run Time)as(top & next & P & Al' & Span & Name' & Live' & Gap' & WC & DM).
assert(Keep:Yb0 Y s t).
{ pose proof(YFb input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q & E);destruct(Bounds p l J)as(F & W & End & Front & _).
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time]. }
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|split;[|intros p len a J C;exact(Keep p len a(Adds p len J)C)]].
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(Yv1 t ws bs pl cut _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_ & _ & _ & _ & _ & _ & Loc' & Origin).
split.
2:{ split;[exact St|split;[|exact Band]].
intros p len c l J S;specialize(Band p len J).
destruct(Loc' c l S)as[LowC|High];[right;lia|].
destruct(Origin c l(conj S High))as[Old|(_ & _ & From & _)].
- exact(CacheGap p len c l J(proj1 Old)).
- pose proof(From hp H);destruct(Bounds p len(Adds p len J))as(_ & _ & End & _);left;lia. }
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yo in Pt,P;rewrite P in Pt;injection Pt as <-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+ intros p l[[J|J]|J];[exact(Order p l(or_introl(or_introl J)))| |exact(Order p l(or_intror J))].
destruct(Origin p l J)as[Old|(_ & _ & From & _)].
* exact(Order p l(or_introl(or_intror Old))).
* pose proof(From hp H);unfold YS;lia.
+ assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(Ya8t s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y
(YOJ cut st item extra)(YOJ cut st next extra)Ms Reg H P Al' Span Cover Ic _ D Byte Keep _).
* intros key In;pose proof ProofBatch0104.QbjU.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
* intros p l[[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q & W & From & To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End QbHM.

Module QbD1.
Import QbPO QbHM Qa8K Qi4.
Import QbHL QbAA QaP6 QbHK Quz.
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
Import Qn8 QaP2 QbzX QbzY Qbim QaIS Qbug Qbny Qew QT Qah Q6F QU Qau Qan Qaj QapK Qlj QQ Qab Qai QXN QJ QaW Qcn Qac Qaa QN Qaq Qar QG Qmd QaAi QajU Qad QdZ QcX.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Import QbgF QbDA QbDB QbDC.
Theorem Yd4Q {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
mapped s ->
YbaR cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
YbaR cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M(R & Other)A B G D E Keep.
split;[|exact Other].
exact(YcAz cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(YOJ cut st item extra)(fun _ _ J=>or_introl J)M R A B G D E Keep).
Qed.

Theorem YlLe(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
aligned 3 buf ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
Ya en(strlit "addr")addr ->YmU en tx addr ->
YbaR cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
YgI en ws bs pl cut X item ->Yo en hp ->YbR en hp ws item ->
w2n ws+40<=w2n bs ->Yba start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next st',YgI t ws bs pl cut(Ygy en t X)next /\
YbaR cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra /\Yb0 extra en t.
Proof.
intros Above Below D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx(R & Static)Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yad _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in Front;lia).
assert(Clear:forall p l,Ydz cut item p l ->YS buf 64 p l).
{ destruct R as(_ & _ & _ & _ & _ & Order & _).
intros p l J;exact(proj2(proj2(proj2(Order p l(or_introl(or_intror J)))))). }
destruct(YcAq en addr buf Me ltac:(pose proof(w2n_lt tx);lia)t rv Key KB Run)
as[(Gl & Scratch)|(u & last & Hit & LocalK & Ev & E & Cl)].
- pose proof(Yc7Y en t ws bs pl cut X item buf L ltac:(lia)Clear Data Scratch)as AtT.
exists item,st;split.
{ exact(Yv1 t ws bs pl cut X _ item AtT(fun p l _ J=>or_introl J)). }
destruct Scratch as(Dom & Byte & Keep).
split.
2:{ intros p len a J C;apply Keep;pose proof(proj2(proj2 Static)p len J);unfold YA in C;lia. }
exact(Yd4Q cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra
Me(conj R Static)ltac:(lia)K Gl Dom Byte Keep).
- pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs cut item ->
YgI z ws bs pl cut X item /\YbR z h ws item).
{ intros p z h Site H Words.
refine(YaZR en z ws bs pl cut X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yam _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Ycy4 cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(YOJ cut st item extra)(fun _ _ J=>or_introl J)Me Key KB ltac:(lia)K ArgIx R Hit)
as[(R1 & Words & K1)|(before & mid & val & Seen & (R1 & Words & K1) & Mark & Exit)];
pose proof R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YF)with 2701132496 in Front;lia);
assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b /\YS buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl(or_introl J)))as(A0 & _ & _ & Away);split;[lia|exact Away]).
+ destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(Ybky start u last h buf rv bs cut st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)ltac:(lia)Clear
Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final & _).
destruct(YhoB cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra
M Base Root L PL B O A K F0 H Low Align LocalK(conj R1 Static)CacheU Ev)as(st' & New & K2).
exists item,st';split.
{ refine(YNv last t ws bs pl cut _ item L E _).
exact(Yv1 last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(Yd4Q cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra
(YP _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+ destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(YjS input ctxt s0 k sys Yck before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(YaN _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YlLc cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra
Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB(conj R1 Static)Mark ltac:(lia))
as(top & next & P & Al' & Grow & Rmid & WC & DM & Km).
assert(ClearNext:forall p l,Ydz cut next p l ->YS buf 64 p l).
{ destruct(proj1 Rmid)as(_ & _ & _ & _ & _ & OrderM & _).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof(proj1 Rmid)as(Name' & _ & Ready' & _ & Gap' & _).
pose proof(Ready' top P)as Live'.
pose proof(Yd4Q cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra
(YP _ _ _ _ Mark(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K
(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite <-Gu in Name'.
destruct(Ybky start u last top buf rv bs cut st ws pl(Ygy before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)ltac:(lia)ClearNext
Align LocalK(YNv mid u ws bs pl cut _ next L Exit DM)(Yv3 mid u top ws next Exit WC)
Name' Size(QajU.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final & G).
destruct(YhoB cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra
M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(Yv3 mid u top ws next Exit WC)Ev)as(st' & New & K2).
exists next,st';split.
{ refine(YNv last t ws bs pl cut _ next L E _).
refine(Yv1 last ws bs pl cut _ _ next Final _).
intros b len _[J|(J & Wide & From & To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
- intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
- intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yo(Yl last)q);rewrite <-E;exact Q. }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
change(memory(Yl u)a=memory en a);rewrite Exit;change(memory mid a=memory en a).
rewrite(Km p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(Yd4Q cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra
(YP _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QbD1.

Module QbUd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbTH QbYQ Qc4 Qzi Qix Qad Qd2 Qaq QjO Qem QqU QdU.
Open Scope N_scope.

 
Lemma YdBL {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns other
(lefts rights:word 64->N->Prop):
let Guard:=fun area:word 64->N->Prop=>fun _ :word 64=>fun ps rs zs=>
forall p l,area p l ->Ycr ps rs zs p l in
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Guard lefts) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first other(Guard rights) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(Guard(fun p k=>lefts p k \/rights p k)).
Proof.
intros Guard(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & Less) & IX)
(_ & h & b & t & y & _ & _ & _ & H & Dir & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & More) & _).
assert(h=hp)by(unfold Yo in A,H;rewrite A in H;now injection H);subst h.
pose proof(YciZ s hp dir parts b records t zones y D Dir)as Joint.
pose proof(Yci0 parts b records t zones y)as Both.
assert(Ret:forall p l,Ycr parts records zones p l ->
Ycr(joined_parts parts b)(Yayx records t)(Yaqz zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(Yayx records t),(Yaqz zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L & M & N0);split;[exact L|split].
+ intros ad[R _];exact(M ad R).
+ intros ad k p l[R _] [(q & i & Z & U & V)_];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+ intros p k[L|R];[exact(Ret _ _(Less p k L))|apply Both;right;exact(More p k R)].
Qed.
End QbUd.

Module QQD.
Import QaP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qa9M Q8L QbM Qas QdU Qd2 QdJ QbC QbW Qix Qh5 QmF Qbf Qaq Qar Qi4 QajU Qad Qcb.
Open Scope N_scope.
Import alignment.

Import QaIS Qba8 QDZ.
Import Qa7s.

Import QbUd Qa8K QfR QX0 QaR.

Definition Yb63 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)item(extra:word 64->N->Prop) :=
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra
(fun _ ps rs zs=>forall p l,extra p l ->Ycr ps rs zs p l) /\
(forall flag h r,Yo s h ->FLOOKUP(globals s)(Yae flag)=Some(ValWord(Yv r)) ->
Yay s h r ->Yat extra r) /\
Yat extra item /\
(forall p k,extra p k ->w2n buf+64<=w2n p /\w2n p+k<=w2n tx).

Lemma YlK6 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
w2n arr+128<=w2n buf ->
Yaym cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
Yb63 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
YbaR cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros Low(Name & Size & Live & Loc & Gap & Order & Reg) (Watch & Index & Cache & Band).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Y6s cut st item).
set(both:=fun b len=>owns b len \/Y b len).
assert(Base:YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun _ ps rs zs=>forall p l,Y p l ->Ycr ps rs zs p l)).
{ destruct Reg as(T & hp & parts & records & zones & old & fresh & ix & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX). }
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _).
split;[|exact(conj(Index true h st Ptr Name(Live h Ptr))(conj Cache Band))].
refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj _ _)))))).
- intros p k[J|J];[exact(Order p k J)|specialize(Band p k J);unfold YS;lia].
- split.
+ refine(Yd8 s bs tx msg fence first _ _(Yp6 s bs tx msg fence first both extra(proj1 Reg)(proj1 Watch))_).
intros p k[J|[J|J]];[left;now left|left;now right|now right].
+ destruct(YdBL s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both extra Y extra Base Watch)
as(_ & hp & parts & records & zones & old & fresh & ix & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect) & IX).
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj Protect _))IX).
destruct Reg as(_ & h0 & _ & _ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Apart) & _).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
intros q Nq Ready p k a l[S|S];[exact(Apart q Nq Ready p k a l S)|exact(Index false hp q H Nq Ready p k a l S)].
Qed.
End QQD.

Module QbPP.
Import QaP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qa9M Q8L QbM Qas QdU Qd2 QdJ QbC QbW Qix Qh5 QmF Qbf Qaq Qar Qi4 QajU Qad Qcb.
Open Scope N_scope.
Import alignment.

Import QaIS Qba8 QDZ.
Import Qa7s.

Import QbUd Qa8K QfR QX0 QaR.

Import QQD.

Lemma YlGp {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
YbaR cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
Yaym cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item /\
Yb63 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Proof.
intros((Name & Size & Live & Loc & Gap & Order & Rt & hp & parts & records & zones & old & fresh & ix &
H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX) & St & Cache & Band).
split.
- refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj(fun p k S=>Order p k(or_introl S))_)))))).
split.
+ refine(Yd8 s bs tx msg fence first _ _ Rt _).
intros p k[S|S];[now left|right;now left].
+ exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ _))IX).
* intros p k A;exact(Protect p k(or_introl A)).
* intros r Nr Ready p k a len A;exact(Ix r Nr Ready p k a len(or_introl A)).
- split;[split|split;[|exact(conj Cache Band)]].
+ exact(Yd8 s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+ exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat(fun p k A=>Protect p k(or_intror A)))IX).
+ intros flag h r Ptr Nr Ready.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct flag.
* assert(r=st).
{ apply(Ya6 s hp hp r st(YaO s hp r Ready)
(YaO s hp st(Live hp H)));rewrite Name in Nr;now injection Nr. }
now subst r.
* intros p k a len A;exact(Ix r Nr Ready p k a len(or_intror A)).
Qed.
End QbPP.

Module QQT.
Import QaP6 QaFr QbD1 QQD QbPP Qi4 QbAz QEO QabC Qad QaR.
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
Import QaA Qn8 Qbui QbpJ Q5q QE4 Qbnz QbpL Qew Qas Qyv QT Q6F QU QbC Qan Qagz QwY QapK Qa6 Qai QJ QbW QN QG QsV QwS QrX Qcb QdZ QcX.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import QbDD QbDE Qbw2 QaIS QPc Quz QaP2 QOK.
Local Abbreviation index_body := (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Definition YbMs {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra :=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
YgI s ws bs pl cut X item /\
((forall p k,Ydz cut item p k ->YKS buf tx packet p k) /\
YaRw mid ws bs pl cut tx item) /\
Y19 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item /\
Yb63 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.

Theorem Ykhl(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
Ydc en bs tx buf arr msg(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr /\YmU en tx addr) ->
YjJ en bs tx buf arr ->Ylr en bs bo buf(Ydu sources) ->
Ykf en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
Yl6 en msg ->YgI en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,Ydz cut item p len ->YKS buf tx packet p len) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
Y19 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
Ykf t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)
(Ygy en t X) ->
forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
YaRw mid ws bs pl cut tx item ->
Yb63 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
Yb0 extra en t /\
YbMs cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ygy en t X)sources extra.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr & Key & ArgIx)Prot Peers LoopU Heads Data World Band Run Old Post mid Wmid FromMid Watch.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in Front;lia).
destruct(YTm en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X
(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hp & r & ix & Named & Width & (Ix & _) & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ret & _).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YbRp input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End & Work).
destruct(YbkD cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st & Res).
pose proof(Yv1 en ws bs pl cut X(Ydz cut item)item Data(fun p l J _=>J))as Exact.
assert(Bounds:w2n tx<=w2n packet /\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbR en hp ws item).
{ refine(YVa en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(YlK6 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(YlLe cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ydz cut item)ws item st addr hp rv t extra Above Below
D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next & st' & Result & Returned & Keep).
split;[exact Keep|].
destruct(YlGp cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New & PostWatch).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Owned).
refine(Yv1 t ws bs pl cut _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- split.
{ split.
- destruct(Yc7U en t ws bs pl cut item next hp buf tx packet
H(proj2 Bounds)K(proj1 Bounds)Band Result)as(_ & _ & _ & _ & _ & _ & _ & NextBand).
exact NextBand.
- intros original Seed p width0 High Early.
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
destruct(Origin p width0 High)as[J|(_ & _ & Fresh & _)].
+ exact(FromMid original Seed p width0 J Early).
+ pose proof(Fresh hp H);lia. }
split;[|exact PostWatch].
apply(Yc5I cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_ & _ & Fresh & _)].
+ exact(proj1(proj1 Old p len J)q l(or_introl S)).
+ pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_ & _ & Bound & _).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End QQT.

Module Qb4Z.
Import QbrW QQT QQD QEO.
Import QabC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn8 Quz Q5q QbM Qas Qd2 QbC QavT QwY Qzi Qix QaR Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QOK QfR QOr QTr Qcb QsV Qi4 QAk QaG QrX.




 
Import QbPk QaFr QaP2 QbW.
Lemma Ykht {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u extra=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
YbMs cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
Ykf s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s(fun h a b c=>Yld X s dir packet h a b c /\
forall p k,extra p k ->Ycr a b c p k) ->
Reg t(fun h a b c=>Yld X t dir packet h a b c /\
forall p k,extra p k ->Ycr a b c p k)) ->
YbMs cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros owns Reg(L & w & item & W & Data & Clear & (Peer & Rt & C) & (Watch & IndexGap & Cache & Band)) (Initial & Cov & _)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yo s h ->forall p l,Ydz cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
assert(Carry:Yb63 t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched).
{ split;[|split;[|exact(conj Cache Band)]].
- assert(Old:Reg s(fun _ a b c=>forall p l,watched p l ->Ycr a b c p l)).
{ split;[exact(proj1 Initial)|exact(proj2 Watch)]. }
assert(Max:forall h,Yo s h ->forall p l,watched p l ->w2n p+l<=w2n h).
{ destruct(proj1 Watch)as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
destruct(Post watched Max(YbEp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X watched Initial Old))
as(_ & hp & parts & records & zones & old & fresh & ix & H & B0 & C0 & D0 & E & F1 & G & I & J & K & L0 & M & N1 & O & P & Q & R & (Heat & _ & Protect) & IX).
split;[exact(Ybym s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)(proj1 Watch)Work Grow D B Keep)|].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX).
- destruct Initial as(_ & hp & parts & records & zones & old & fresh & ix & H & _ & _ & _ & _ & _ & _ & Nm & _ & _ & Ready & _ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & _ & Rst & _) & _).
intros flag top r P N0 R;rewrite Name in N0;destruct flag.
+ rewrite Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YE0 s t hp top st r(YaO s hp st Rst)(YaO t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap true hp st H Nx Rst).
+ rewrite Nm in N0;injection N0 as Eq.
destruct Work as(_ & _ & _ & Index & _).
assert(r=ix)by(apply(YE0 s t hp top ix r(YaO s hp ix Ready)(YaO t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap false hp ix H Nm Ready). }
split;[exact L|exists w,item;split;[exact W|split]].
- refine(Y82 s t w bs pl cut X item L D B Keep _ Data).
destruct Work as(_ & _ & Prefix & _).
intros a A E;apply(Keep _ _ a Prefix);unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact Clear|split;[split|exact Carry]];[|exact(conj(Ybym s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_ & hp & parts & records & zones & old & fresh & ix & H & _ & _ & _ & _ & _ & _ & Nm & _ & _ & Ready & _ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & _ & Rst & _) & _).
intros p k High;destruct(Peer p k High)as(Away & Accounts);split.
+ intros q l[I|(top & r & P & N0 & R & S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YE0 s t hp top st r(YaO s hp st Rst)(YaO t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+ intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_ & _ & _ & Index & _).
assert(r=ix)by(apply(YE0 s t hp top ix r(YaO s hp ix Ready)(YaO t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End Qb4Z.

Module QaQK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC QaA Qsw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QUI Qix Qd2.

 
Lemma YdNv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64->N->Prop):
Yl t=Yl s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>forall p l,extra p l ->Ycr parts records zones p l) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>forall p l,extra p l ->Ycr parts records zones p l).
Proof.
intros Frame[Tables(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX)].
assert(Move:forall h reg rs,YcS s h reg rs ->YcS t h reg rs).
{ intros h reg rs G;eapply Yki;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ YzQ _ _ _ _ _ _) /\ _ =>split;[|exact SlabE]end.
all:try match goal with |- _ /\ YzQ _ _ _ _ _ _ =>
split;[exact Packet|eapply Ya2S;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yty s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
Qed.

Import Qb4Z QQT QQD.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qn8 Quz QPc QOK QbPk QbM Qeb Qas QjG Qd2 QlH QgC QqU QY QU QpL QbC QZ QhX QavT QwY QaZ QQ Qi9 Qf0 QaQ Qbt Qab QnP Qaf QJ Qac Qic Q4L Qzi Qes Qix QyA QcP Qavv Qbf QaG QaR Qv9 Qar QG QsV Qi4 QHF Qad Qbo QCI Qsw QahH QaBj.
Import QEO QckD.
Open Scope N_scope.

Lemma Ykg8 {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
Yl t=Yl s ->
YbMs cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
YbMs cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros E(L & w & item & W & Data & Band & (Peer & Rt & Reg) & Watch & Index & Cache & Bounds).
split;[exact L|exists w,item;split;[exact W|split;[exact(YNv s t w bs pl cut X item L E Data)|]]].
split;[exact Band|split].
2:{ split;[exact(YdNv s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first watched watched E Watch)|].
split;[|exact(conj Cache Bounds)].
intros flag h ix Pt Name R.
change(Yo(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yae flag)=Some(ValWord(Yv ix)))in Name.
change(Yay(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(Index flag h ix Pt Name R). }
split.
- intros p k High;destruct(Peer p k High)as(A & B);split.
+ intros q l J;apply(A q l);change(YuO(Yl t)sources q l)in J;rewrite E in J;exact J.
+ intros h ix Pt Name R.
change(Yo(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yae false)=Some(ValWord(Yv ix)))in Name.
change(Yay(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(Yui s t bs tx msg fence first _ E Rt)|].
exact(YcT2 s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X
(Ydz cut item)E Reg).
Qed.

Definition YdNw {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=
forall mid sources watched,
YbMs cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
YbMs cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.

Lemma YfqD {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u(extra:word 64->N->Prop)=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h a b c=>Yld X u dir packet h a b c /\
forall p k,extra p k ->Ycr a b c p k)in
Ykf s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s extra ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) /\
Reg t extra) ->
YdNw cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources watched Payload.
pose proof Payload as(_ & ws & item & _ & _ & _ & (_ & Rt & C) & _).
assert(Bounds:forall h,Yo s h ->forall p l,Ydz cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow & Name & _).
exact(Ykht cut mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched
Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QaQK.

Module QSl.
Import QaQK QQT.
Import Qy0.
 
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

Import QaA QRO QE4 Qa4v Qbb QbM Qew QalG Qas QiW Qac1 Qyv QhO QY QT Qah Q6F QU Qau QbC Qan QZ QGa Qaj Qg6 Qfn Qvv Q9f QAH QaIW QaQz QaQA Qagz QavT QaQB QwY QapK QQ QlT Qa9 QaWd Qai Qdp Qbn Qaf QJ QaW Qac QbW QaQK QEO QgA Qix QmF Q9o Qei Qafv Qaa QaG QN Qaq Qar QG Qx6 Qaz QsV QaQD Qalt Qaqr Qi4 QwS Qare QajU QaQC QaWb Qa1Z QtB QrX Qa0c Qvu Qa0d Qa5N QpJ Qa4w QaVs Qrk QqW Qad Qcb.
Open Scope N_scope.


Definition Yb64 {F}(cut:word 64)(scan u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(X:word 64->N->Prop)sources(watched:word 64->N->Prop) :=
YbMs cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\
(forall p k,watched p k ->X p k) /\Yb0 watched scan u.

Theorem YkPK {F}(cut:word 64)(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\Carry X u) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb0 X u v ->Tables X u ->Tables X v ->Ydc u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yae true)=FLOOKUP(globals u)(Yae true) ->YdNw cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbX scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
(forall inner x s X key slot,reached YbX scan YgD inner ->Inv inner ->
reached YgD inner Yi1 x ->Inv x ->reached Yi1 x(Yh guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->Ydc s bs tx buf arr msg owns X ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->
Yb5 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached YbX scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YmU s tx a) ->Inv t) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X & Ts & Work & Extra) & Sep) & Obs & Snap);split;[split|].
- exists X;split;[exact(Y3y u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(YyA u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(Ynm u v msg E Sep).
- exact(conj(YuP baseline u v tx wanted Obs(YF3 u v tx wanted E))(YCo scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0 & T0 & _) & _) & _).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached YbX scan YgD inner ->Inv(Yl inner) ->
YEH YgD inner Inv YgD).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_ & _ & SInner).
destruct(Ya0t initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected & Field & SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YbQ3 inner Inv(YN _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Yvy,YaiU in Allow;cbn[existsb]in Allow.
pose proof Live as(((X & Ts & Work & Extra) & Sep) & Obs & Snap).
pose proof(Yblr scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qaqr.storage_index_caller_checked as(_ & _ & _ & _ & _ & Decl).
rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(Ybf7 initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as <-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qalt.add_decl as(ps & sh & Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(YaS4 initial scan s(proj1 M)Root R)as(caller & key & slot & idx & nv & _ & _ & _ & A & K & I & V & Shape & _).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(Ybf6 initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as <-.
rename selected into key;destruct CurrentKey as(outer & SlotField & Indexed).
pose proof(Ybf1 s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer /\YhJ s outer key)by(exists outer;auto).
destruct(Ybf0 initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0112.QaIW.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YdNw cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YfqD cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(Ybwr initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(Yn _ _ _ _ _ _ Root R)
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YuP baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YHo scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps & sh & Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(Ybf2 initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0112.QaQA.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YdNw cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YfqD cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(Ybws initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YuP baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YHo scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YbQZ initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.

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

Theorem YkPJ(cut:word 64)(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N)(watched:word 64->N->Prop):
let Carry:=fun X u=>YhU u hp sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\Yb64 cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\Carry X u) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbX scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached YbX scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YmU s tx a) ->Inv t) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(YkPK cut initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R & P & (St & Mark) & Hdr & (Payload & Includes & Past) & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(YRe u v hp sources X E R)|split;[exact(YUe u v bs bo buf _ E P)|split;[exact(conj(Yaaw scan u v bs tx sources E St)(YD3 scan u v bs tx Mark(YKJ u v bs tx E)))|]]].
split;[intro Seed;exact(YaD0 u v msg E(Hdr Seed))|split;[exact(conj(Ykg8 cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
(conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(YmT u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKV u v bs tx buf arr E Q)|split;[exact(Ypa u v bs _ E Rw)|split]].
+ intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R & P & (St & Mark) & Hdr & (Payload & Includes & Past) & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(Yalw u v hp sources X R D B W)|split].
+ refine(Ya49 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row & Member & Width & Seg);exact(proj2(R row Member Width)b len Seg).
+ assert(MarkV:mark_step scan v bs tx).
{ refine(YD3 scan u v bs tx Mark _).
exact(Ybuv u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))
(proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Ybsx scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Ya9a u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload)
(conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Ybgr u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(Ya61 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Ya91 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_ & _ & Prefix & _ & _).
split;[exact(Ya60 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
* intros y G Ly Ky;unfold YA in G.
rewrite(W _ _ y Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky).
* intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0 & T0 & _) & _) & _).
destruct Ii as(_ & _ & Snapshot).
destruct Ix as(((Xi & Ti & Wi & RowsI & _) & _) & _).
apply(Ya3O initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+ intros row In Width Local;exact(proj1(RowsI row In Width)).
+ intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.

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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

 

 
Theorem YjcE(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\Yb64 cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YF<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached YbX scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydc s bs tx buf arr msg owns X ->Yb64 cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables(Ygy s t X)t ->Ydc t bs tx buf arr msg owns(Ygy s t X) ->
YhU t hp0 sources(Ygy s t X) ->
Yb64 cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygy s t X)sources watched) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YkPJ cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof Live as(((X & Ts & Work & Rows & G & (St & Mark) & Hdr & Cache & Link & ((Prot & Rws & Wy & W24) & TxS)) & Stable) & Obs & Snap).
assert(KB:FLOOKUP(globals s)Ybz=Some(ValWord buf))by(rewrite(YTZ sys s _(YN _ _(proj1 M)_ _ Sys)(Yn _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S & NextData).
destruct Ts as(Reg & Cov & Sep & Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_ & h0 & parts & records & zones & old & fresh & ix & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as <-;lia. }
pose proof(YaN _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Ya0s s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu & os0 & r72 & fs & Hu & B0 & B72 & Tr & Rd & TxHu & Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs /\len=Yc5(YE bs)arr).
set(extra:=fun b len=>(Ydu sources b len \/YOG bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaP s bs)(block_rows++[YaC])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybb s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->Yay s hu r).
{ pose proof(proj2(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq & parts0 & records0 & zones0 & old0 & fresh0 & ix0 & Hq & _ & Bp & _ & Gp & StrongP & _).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yg8 s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->YnP s hp bo bo bs r ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yas ix=60 ->Yay s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->YS b len buf 64) /\Yat extra r /\Yat extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1 & A1 & R1 & I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2 & A2 & R2 & I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya6 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_ & (_ & S1) & _);destruct B72 as((_ & S2) & _);change(Yj s bs 72=Word(Yv r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc5;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc5;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1 & _).
pose proof(YQV s hu ix Ready c w Sg)as Up;left;unfold Yc5;lia. }
destruct(YdAt input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuO s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0]))S E ltac:(lia))as((Wt & Post) & StableT & Observed & Outer & Kept & NewGeometry & Moved & Row72 & MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(YayM s t hp0 sources X(Ygy s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(YaFX t bs bo buf extra(Ydu sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Ya0z s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YA,Yc5;lia. }
assert(WyT:forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YA in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky). }
assert(W24T:forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YA tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow & MovedIx).
assert(KeepStart:Yb0(YOG bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YTm t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygy s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & NameT & SizeT & (LiveT & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _ & _).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_ & _ & ApRow & _).
assert(Bt:List.Forall2(YaP t bs)block_rows os0).
{ apply(Y1W s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yacj);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybb t hpt r).
{ intros r I;apply(YaDV s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeL t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1 & o2 & B1' & B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Yr0 t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaO t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya6 t hp' hpt r' row(YaO t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaO t hpt row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(Yj t bs 72=Word(Yv r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YD3 scan s t bs tx Mark _).
exact(Yhca input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X
(YuO s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:Yqs scan t bs tx sources).
{ refine(Ya41 scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Ybx scan msg ->Yl6 t msg).
{ intro Seed.
refine(YaZS s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0 & oss & fss & wss & PtrR & _ & _ & _ & _ & _ & MFR & FHR & _).
apply(YaKH s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcB bentry bs ->YcB t bs).
{ intro InitialIndex.
pose proof(Yfbl input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuO s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Ygy s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(YuP baseline s t tx wanted Obs Observed)(YHo scan s t _ _ tx Snap E Outer))).
Qed.
End QSl.

Module QTY.
Import QQD QfR Qi4 Qar.
Import Qy0.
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

Import QaA QE4 QaW3 Qew Qas Qyv QhO QT Qah QbC Qan QGa Qaj Qg6 Qfn Qvv QwY QQ Qa6 QlT Qai Qaf QJ Qa5Y QQT QSl QEO Qaa QN Qaq QG Qx6 Qmd Qaz QsV Qaqr QtB QrX Qvu QfG QdZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yhb6(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let wanted:=YgB pl bo in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\Yb64 cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YF<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ybx scan msg ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
refine(YjcE cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _ Run Cut).
intros u X Hit Live Ts Work((L & ws & item & W & Data & (Band & FromMid) & High & Watch) & Inc & Past)KB ScanIx.
destruct Live as(((Y & _ & _ & _ & Peers & _ & Hdr & _ & _ & ((Prot & _) & _)) & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as ToMid.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
destruct(YaEu start scan u(proj1 M)ToMid Hit)as(call0 & addr & slot & _ & _ & _ & Addr & _).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)YbX scan _ _
(YN _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(YaFB start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources
(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(Yk1v cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(Ykhl cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept & New).
split;[exact New|split].
+ intros p k0 J;left;exact(Inc p k0 J).
+ intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.


Theorem Ylmv(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let wanted:=YgB pl bo in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\Y2a cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YF<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ybx scan msg ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
pose proof(Yhb6 cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo
(fun _ _=>False)D Sys At U Pair Key)as Step.
assert(Start:Inv scan)by exact Entry.
destruct Start as(((X & Ts & Work & Rows & Peers & Marks & Hdr & (L & w & item & W & Data & Band & High) & Rest) & Sep) & Obs).
specialize(Step ltac:(split;[split;[exists X|exact Sep]|exact Obs];
refine(conj Ts(conj Work(conj Rows(conj Peers(conj Marks(conj Hdr(conj _ Rest)))))));
split;[|split;[intros p k0 J;contradiction|intros p k0 a J;contradiction]];
split;[exact L|exists w,item];refine(conj W(conj Data(conj Band(conj High _))));
split;[|split;[intros flag h r P N R b l c m J;contradiction|split;[intros b l c m J;contradiction|intros b l J;contradiction]]];
destruct High as(_ & Rt & _ & hp & parts & records & zones & old & fresh & ix &
H & B & C & D0 & E & F1 & G & I & J & K & L0 & M & N1 & O & P & Q & R & (Heat & _) & IX);
split;[exact(Yd8 scan bs tx msg fence first _ _ Rt(fun _ _ A=>False_rect _ A))|exists hp,parts,records,zones,old,fresh,ix];
do 17(split;[assumption|]);split;[split;[exact Heat|intros p l A;contradiction]|exact IX])
Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut).
destruct Step as(((Y & Ty & Wy & Ry & Py & My & Hy & ((Ly & wy & next & World & Dy & By & HighY & _) & _) & RestY) & SepY) & ObsY).
split;[split;[exists Y|exact SepY]|exact ObsY].
refine(conj Ty(conj Wy(conj Ry(conj Py(conj My(conj Hy(conj _ RestY))))))).
split;[exact Ly|exists wy,next;exact(conj World(conj Dy(conj By HighY)))].
Qed.
End QTY.

Module QWf.
Import Qy0.
Import Qac.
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

Import QaA QE4 QaW3 Qew Qas Qyv QhO QT Qah QbC Qan QGa Qaj Qg6 Qfn Qvv QwY QQ Qa6 QlT Qai Qaf QJ Qa5Y QSl QEO Qaa QN Qaq QG Qx6 Qmd Qaz QsV Qaqr QtB QrX Qvu QfG QdZ.
Import QTY QD3 QabC Qn8 QaP2 Q8L.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yi6y input ctxt s0 k sys scan last final ws baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let cut:=Ydr arr in
let wanted:=YgB pl bo in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\Y2a cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->Inv scan ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
Yah bs tx ->w2n(YE bs)+52<=w2n bo ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ybx scan msg ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->
Inv last /\exists next,YgI final ws bs(n2w 88)cut
(fun p k=>YS p k packet 96)next.
Proof.
intros D start Sys At U Pair cut wanted owns Tables Inv Key Entry Floor BoArr ArrBuf BufTx Al Selected Directory Ord KeyBo Nib SP PL Room Size Warm Time Run Cut W Exit.
pose proof Ord as(BsKey & _).
assert(Min:sourceBase<=w2n bs /\88<=w2n pl).
{ unfold sourceBase;change(w2n YF)with 2701132496 in SP;lia. }
assert(End:w2n cut+176=w2n arr+128)by(apply Yaau;lia).
pose proof(Ylmv cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo D Sys At U Pair Key Entry
ltac:(lia)Floor(proj1 Min)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia)BufTx Al Selected Directory ltac:(lia)KeyBo BoArr ArrBuf BsKey Nib SP PL ltac:(lia)ltac:(lia)Room Size Ord ltac:(lia)Warm Time Run Cut)as Done.
split;[exact Done|].
destruct Done as(((X & Ts & _ & _ & _ & _ & _ & (Low & w & item & W0 & Data & (Band & _) & _) & _) & _) & _).
rewrite W in W0;injection W0 as <-.
pose proof(proj1(proj1 Ts))as(h & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
pose proof(YNv last final ws bs pl cut X item Low Exit Data)as Post.
exists item;refine(Yg1l final ws bs(n2w 88)cut item buf tx packet ltac:(lia)_).
destruct Post as(Start & Place & Slot & Width & Header & Ready & Loc & _).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QWf.

Module QUE.
Import Qy0.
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

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QT QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QJ Qac QD3 Qx6 QWf QEO QaR QN Qaq QG Qaz QsV QtB QrX Qvu QfG QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QY QaO QaG QU Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Lemma YaOw {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):
YZ s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
YLt s dir tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->
Ylr s bs bo buf X.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Span Before Hi Above hp r ix Ptr(_ & (_ & Slot) & _ & _ & _ & Ready & _)Name Width Live.
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybg s bs _ os YaC Block ltac:(apply List.in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq & Apart).
change(Yj s bs 72=Word(Yv q))in Field.
assert(r=q)by(apply(Ya6 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YS;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YS;lia.
Qed.

 
Theorem Yi6x input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let cut:=Ydr arr in
let wanted:=YgB pl bo in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\Y2a cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn scan u tx wanted /\Ykj scan u tx in
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
forall reserve X,
Yr4 reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc scan bs tx buf arr msg owns X ->
YhU scan hp0 sources X ->
YZ scan bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n) ->
(forall p k,Ydu sources p k ->w2n fence<=w2n p) ->
Y2a cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(YcB bentry bs ->YcB scan bs) ->
YnL bentry bs bo arr tx buf wlo scan ->
(forall a,YA tx 72 a ->memory scan a=memory bentry a) ->
YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
Yah bs tx ->w2n(YE bs)+52<=w2n bo ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ybx scan msg ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->
Inv last /\exists next,YgI final ws bs(n2w 88)cut
(fun p k=>YS p k packet 96)next.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg & Window & Sep & Read & Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit.
pose proof(YaR3 scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y2n scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yv ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(YaOw scan bs tx msg fence first bo buf dir owns(Ydu sources)Rt Span Before Hi Above)as Peers.
pose proof(YaOx scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Ybx scan msg ->Yl6 scan msg).
{ destruct Rt as(h & os & fs & ws0 & _ & _ & _ & _ & Bound & FM & _).
exact(YaDZ scan msg dir tx Span ltac:(lia)). }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YKJ scan scan bs tx eq_refl))(conj Hdr(conj Payload(conj Link(conj Carry Tx))))))))).
- exact(conj(YF3 scan scan tx wanted eq_refl)(YSI scan tx)). }
exact(Yi6y input ctxt s0 k sys scan last final ws scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo
D Sys Path U P Key Initial Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit).
Qed.
End QUE.

Module QOy.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import QKY.
Import HostMemory.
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
Import QaA Qig QcH Qn8 Quz QbR Qew Qas QhO QT Qah QU QbC QqH Qan QGa Qg6 Qfn Qvv QJ4 QdL Qa6 QlT Qcs Qai Qaf QJ Qcn Qac QqZ QgK QBG Qr6 Qye QD3 Qta Qyo Qx6 QUE QAt Qaa QN Qaq Qar QG Qaz QsV QwS QtB QrX QfG QqW Qcg QbJ Qad QdZ QF9.
Import QAO QwY Qyv.
Import Qvu QEO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yi4x input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4(Ydz(Ydr arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
YFj item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbG,b)=(None,final) ->
let High:=Ydz(Ydr arr)item in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
exists mid,reached YbG b YbX mid /\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
Yj mid bs 32=Yj b bs 32 /\account_snapshot b mid bs tx /\
YgI mid ws bs pl(Ydr arr) (Ydz(Ydr arr)item)item /\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X /\Ydc mid bs tx buf arr msg owns X /\
exists hp0 outer sources hp old fresh warm,
Yo tailfin hp0 /\Yia tailfin tx hp0 outer sources /\
YhU tailfin hp0 sources(Ydu sources) /\
(forall w q,YaA en w q ->Yat(Ydu sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
Yf5 tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm /\
(forall row,List.In row sources ->Yas row=32 ->
Yat(YFn(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yia mid tx hp0 outer sources /\
((forall row,List.In row sources ->Yas row=32 ->w2n packet+96<=w2n(Yv row)) /\
exists last rv,evaluate(YbX,mid)=(Some(panSem.Return rv),last) /\
Yl final=Yl last /\clock final=clock last /\
(YcB b bs ->YcB last bs) /\
YnL b bs bo arr tx buf lo last /\
(forall a,YA tx 72 a ->memory last a=memory b a) /\
(Yqs mid last bs tx sources /\mark_step mid last bs tx) /\
Ykj mid last tx /\
(exists Z,Ykf last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
Ydc last bs tx buf arr msg owns Z /\YhU last hp0 sources Z /\
Ylr last bs bo buf(Ydu sources) /\
Y2a(Ydr arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\

exists next,YgI final ws bs(n2w 88) (Ydr arr)
(fun p k=>YS p k packet 96)next).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words.
assert(HighSeed:forall p k,High p k ->seed p k).
{ destruct Iterator as(_ & _ & chosen & _ & _ & _ & _ & Parts & _).
intros p k H;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YauK b final CodeB Run)as(first_head & mid & _ & _ & _ & Site & _).
exists mid;split;[exact Site|].
destruct(history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)
as(Transport & StableB & _ & SepMid & _ & Link & Carry & Tx & (last & rv & Eval & Exit & Clock) & KeepBlock & _ & _ & _ &
X & Ext & RegX & WorkX & h0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Sep & Directory & Use & MidData & _ & _ & Payload).
split;[exact Transport|].
split.
{ unfold Yj;apply KeepBlock;right;unfold YA.
rewrite Yq by(pose proof(w2n_lt buf);lia);lia. }
split;[exact StableB|split;[exact MidData|]].
exists X;refine(conj Ext(conj RegX(conj WorkX _))).
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep(conj Directory _))))))))).
destruct Use as(Above & Use);split;[exact Above|].
destruct Use as((_ & Rt & _) & WarmMid & _ & RowX).
assert(InFence:forall p k,Ydu sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & FM & _).
intros p k(r & J & W & Part);pose proof(YqX tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YbG b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YF)with 2701132496 in Sponge;lia).
destruct(Yi6x input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo
D RootSys(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Site))U P Key(Ydz(Ydr arr)item)X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Time Eval ltac:(lia)Name Exit)
as((((Z & Post & WorkZ & RowsZ & Geo & St & _ & PayloadZ & LinkZ & CarryZ & TxZ) & _) & _ & Snap) & Data).
exists last,rv;do 8(split;[assumption|]).
split;[exists Z;exact(conj Post(conj WorkZ(conj RowsZ(conj Geo PayloadZ))))|exact Data].
Qed.
End QOy.

Module QU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qas QbC QqH QhX QdL QlT Qyn Qa5D QEJ Qac Qye Qbp8 QaR Qar QrX QHF Qad QauJ QF9.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qyo QKY Qr6 QD3 Qo7 QcH Qaq Qcb.

Lemma YaV4(t en b:S)bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws:
YFj item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaA en ws item ->
YlU t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
YmG bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
forall p len,seed p len ->
88<=w2n p /\24<=len /\(forall hp,Yo b hp ->w2n p+len<=w2n hp) /\
w2n arr+128<=w2n p /\YS p len packet 96 /\
(w2n p+len<=w2n tx \/ w2n packet+96<=w2n p).
Proof.
intros(h & outer & src & hp & old & fresh & warm & Parts & Ptr & _ & Rows & _ & _ & _ & _ & Both)
Frame Live(_ & _ & _ & _ & Keys)Bands Arr Bs Tx Order p len Part.
assert(Top:forall q,Yo b q ->q=h).
{ intros q H;change(Yo(Yl b)q)in H;rewrite Frame in H.
unfold Yo in H,Ptr;rewrite Keys in H by(cbn;tauto);rewrite Ptr in H;now injection H. }
destruct(proj1(Parts p len)Part)as[(Seg & Low)|Source].
- pose proof(Yaau arr Arr)as Cut.
destruct Live as(q & H & _ & _ & _ & _ & _ & _ & _ & Ready).
pose proof(YHH en q item p len(YaO en q item Ready)Seg)as(_ & Wide & Fit).
assert(E:q=h)by(apply Top;change(Yo(Yl b)q);now rewrite Frame).
pose proof(Bands p len Seg)as Range.
split;[lia|split;[exact Wide|split]].
+ intros top At;rewrite(Top top At),<-E;exact Fit.
+ unfold YS;lia.
- pose proof(YdZX t h src _ Rows Ptr p len Source)as(Start & Wide & Fit).
destruct Source as(r & I & W & J).
pose proof(YHH t h r p len(proj1(Rows r I W))J).
pose proof(proj1(Both r I W)).
refine(conj Start(conj Wide(conj _ _))).
+ intros top At;rewrite(Top top At);exact(Fit h Ptr).
+ unfold YS;lia.
Qed.
End QU8.

Module QT5.
Import Qaq QnP QsV.
Import QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT Qar Qad QJ Qac.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yco0(t en b:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)dir seed item ws:
YFj item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaA en ws item ->
YI5 en dir ->Yo1 en dir tx ->w2n tx<=w2n packet ->
forall hp parts c k,YRO b hp dir 20 24 parts c k ->
forall p len,seed p len ->YS c k p len.
Proof.
intros(h & outer & src & top0 & old & fresh & warm & Parts & _ & _ & Rows & _ & _ & _ & _ & Both)
Frame Live(top & ps & rs & zs & ix & Dir & _ & _ & Gap)
((bound & other & recs & zones & Catalog & Limit & _) & _)Low hp pieces c k Piece p len InSeed.
pose proof(f_equal(@memory 64 _)Frame:memory b=memory en)as Same.
destruct(proj1(Parts p len)InSeed)as[(Seg & _)|(r & I & W & J)].
- refine(Gap ws item Live c k(or_introl _)p len Seg).
refine(YvN en b top hp dir ps pieces rs zs Dir _ c k(or_introl Piece)).
intros;now rewrite Same.
- assert(Read:Yea en bound dir other recs zones c k).
{ refine(YvN en b bound hp dir other pieces recs zones Catalog _ c k(or_introl Piece)).
intros;now rewrite Same. }
pose proof(Limit c k Read);pose proof(proj1(Both r I W)).
pose proof(YHH t h r p len(proj1(Rows r I W))J).
left;lia.
Qed.

Lemma Yb0R(s:S)hp dir registry R X(seed:word 64->N->Prop):
YiX s hp dir registry R X ->
(forall parts c k,YRO s hp dir 20 24 parts c k ->
forall p len,seed p len ->YS c k p len) ->
YiX s hp dir registry R(fun p len=>X p len \/seed p len).
Proof.
intros(Name & Low & A)Clear.
destruct(YI1 _ _ _ _ _ A)as(ks & ns & ord & half & AT).
refine(conj Name(conj Low(Y0C _ _ _ _ _ ks ns ord half _))).
refine(Y66 s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl
(fun _ _ _ _ _=>eq_refl)_(fun _ V=>V)).
apply Y6C;intros p len Own c k Seg.
pose proof(YT9 s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
destruct Own as[Private|[[Old|New]|Member]].
- exact(YIf _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
- exact(YIf _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_introl Old))).
- exact(Clear _ c k Piece p len New).
- exact(YIf _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.

Lemma Yb0S(s origin:S)hp registry R packet X seed:
Yfd X origin s hp registry R packet ->
Yazu seed hp registry R ->
Yfd(fun p len=>X p len \/seed p len)s s hp registry R packet.
Proof.
intros((Group & Old & _) & Regions)New.
refine(conj(conj Group(conj _(fun _ _ _ _ _=>eq_refl)))Regions).
intros p len[O|Nw];[exact(Old p len O)|exact(New p len Nw)].
Qed.

Lemma Yco1(s:S)bs tx buf arr msg owns X(seed:word 64->N->Prop):
Ydc s bs tx buf arr msg owns X ->
Ydc s bs tx buf arr msg owns(fun p len=>X p len \/seed p len).
Proof.
intros((K & Mark) & B & L & I & Look).
refine(conj(conj(or_introl K)_) (conj(or_introl B)(conj(or_introl L)(conj _ _)))).
- intros h r H R A p len P;left;exact(Mark h r H R A p len P).
- intros h r H R A p len P;left;exact(I h r H R A p len P).
- intros h old fresh warm H Bl Tx Msg G a C.
destruct(Look h old fresh warm H Bl Tx Msg G a C)as(p & len & Part & At).
exists p,len;exact(conj(or_introl Part)At).
Qed.
End QT5.

Module QWq.
Import Qaq QnP QsV.
Import QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT Qar Qad QJ Qac.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QAk QbA.
Import QP8 QJ4 QD3 Quz QUv Qeu.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem Yi6o(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:
YFj item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaA en ws item ->
YlU t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
YmG bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YI5 en dir ->Yo1 en dir tx ->
YwR b dir buf tx(Ydz(Ydr arr)item) ->YrR b bs ->
YbT b tx ->named_storage_index_covered b X ->
Ydc b bs tx buf arr msg owns X ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd X origin b hp registry regions packet /\YiX b hp dir registry regions X /\
YkA registry regions records zones /\
forall p len,seed p len ->
(forall c k,regions c k ->YS p len c k) /\
forall ad r,registry ad r ->
(forall c k,YV r c k ->YS p len c k) /\YS p len ad 24) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) ->
exists Y,(forall p k,seed p k ->Y p k) /\
Yr4(Ydz(Ydr arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y /\
Ydc b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work
(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q &
(Heat & (origin & registry & regions & Group & Accounts & Private & Away) & Named) & IX).
pose proof(Yb4X b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/seed p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(Yco1 b bs tx buf arr msg owns X seed Work))).
refine(conj _(conj Span(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(Yb0S b origin hp registry regions packet X seed Group _) (conj _ Private)).
- intros p len Part.
destruct(YaV4 t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low & Width & Bound & _).
exact(conj Low(conj Width(conj(Bound hp A)(Away p len Part)))).
- exact(Yb0R b hp dir registry regions X seed Accounts
(Yco0 t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws
Seed Frame Live Cache Limits Order hp)).
Qed.
End QWq.

Module QWr.
Import Base.
Import words.
Import panSem.
Import QK0 Qa9w QbA QaR QY Qar Qbm QbW Qcb Qbn QaO QaT Qaz Qa9 Qaq Qad QaI Qbb Qeu QAk Qzi Qbf6 Q4N QCo Qix.
Open Scope N_scope.

Import finite_map.
Import QaG QP8 QwS QMP QbM Qxh Qa4 QNj Qbzi.

 
Lemma Yi5q {F}(s:state 64 F)bs tx msg fence first owns buf arr:
YZ s bs tx msg fence first owns ->
YjJ s bs tx buf arr ->YAj s ->
YrR s bs /\
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b len,YV ix b len ->YS b len buf 64.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _)Prot Pair.
assert(R:forall r,List.In r(old++fresh) ->Ybb s top r).
{ intros r J;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl J)))). }
split.
- split;[exact Pair|].
intros hp ix row P Name Si Ready Eq.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
destruct(Ybg s bs _ _ YaC Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & ListEq & (_ & Field) & _).
change(Yj s bs 72=Word(Yv q))in Field.
change(Yv row=theWord(Yj s bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(Member:List.In q(old++fresh))by(apply in_or_app;left;rewrite ListEq;apply in_elt).
assert(row=q)by(exact(Ya6 s top top row q(YaO s top row Ready)(R q Member)Eq)).
subst row;intros b len c k B C.
exact(proj1(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))b len c k
(or_intror(or_intror(ex_intro _ q(conj Member B))))C).
- intros hp ix P Name Si b len Seg.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
destruct(proj2(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))buf 64 b len(conj eq_refl eq_refl)Seg);[now right|now left].
Qed.

 
Theorem Ya4Z {F}(prior s:state 64 F)bs tx msg fence first owns buf arr dir(keep:word 64->N->Prop):
YZ s bs tx msg fence first owns ->
YjJ s bs tx buf arr ->YAj s ->
Yq0 prior s ->
(forall h,Yo prior h ->w2n h<=w2n tx) ->
(forall h ix,Yo prior h ->FLOOKUP(globals prior)(Yae true)=Some(ValWord(Yv ix)) ->
Yay prior h ix ->w2n dir<=w2n(Yv ix) /\
Yat(fun p k=>keep p k /\w2n p<w2n h)ix) ->
YwR s dir buf tx keep /\YrR s bs.
Proof.
intros Rt Prot Pair Origin Limit Old.
destruct(Yi5q s bs tx msg fence first owns buf arr Rt Prot Pair)as(Sep & Buf).
split;[|exact Sep].
intros hp ix H N I b len Seg.
destruct(Origin hp ix H N I)as(h & P & G & R).
destruct(Old h ix P G R)as(Low & Away).
pose proof(Ytj prior h ix b len(YaO prior h ix R)Seg).
destruct R as(Base & Width & Wide & Live).
pose proof(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Limit h P).
unfold Ydbm;split;[lia|split;[lia|split;[exact(Buf hp ix H N I b len Seg)|]]].
intros p k K;destruct(N.lt_ge_cases(w2n p)(w2n h))as[Earlier|Later];[|left;lia].
destruct(Away p k b len(conj K Earlier)Seg);[now right|now left].
Qed.
End QWr.

Module QNu.
Import Qaq QnP QsV.
Import QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT Qar Qad QJ Qac.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QAk QbA.
Import QP8 QJ4 QD3 Quz QUv Qeu.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QWq QWr QwS Qxh Qa4 QCo QrX Qcb.

 
Definition Ymb(tx:word 64)prev(p:word 64)len :=
88<=w2n p /\16<=len /\w2n p+len<=w2n tx /\
forall c k,YV prev c k ->YS p len c k.

Lemma YcAO(t en:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)seed item prev:
YFj item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yo6 tx prev item ->
forall p len,seed p len ->forall c k,Ymb tx prev c k ->YS p len c k.
Proof.
intros(h & outer & src & hp & old & fresh & warm & Parts & Ptr & _ & Rows & _ & Floor & _)
Step p len Part c k(L & W & End & Clear).
destruct(proj1(Parts p len)Part)as[(Seg & _)|(r & I & Width & Seg)].
- destruct(Step c k L W End Clear p len Seg);[now right|now left].
- pose proof(YHH t h r p len(proj1(Rows r I Width))Seg).
specialize(Floor r I);right;lia.
Qed.

Theorem Yi6n(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:
YFj item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaA en ws item ->
YlU t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
YmG bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YI5 en dir ->Yo1 en dir tx ->
YaA sys v prev ->
(forall w0 i w q,YaA sys w0 i ->YaA en w q ->Yo6 tx i q) ->
YjJ b bs tx buf arr ->YAj b ->
Yq0 sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix) /\Yat(YV ix)prev) ->
YbT b tx ->named_storage_index_covered b X ->
Ydc b bs tx buf arr msg owns X ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd X origin b hp registry regions packet /\YiX b hp dir registry regions X /\
YkA registry regions records zones /\
(forall c k,regions c k ->(c=packet /\ k=96) \/ Ymb tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,YV r c k ->Ymb tx prev c k) /\Ymb tx prev ad 24) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) ->
exists Y,(forall p k,seed p k ->Y p k) /\
Yr4(Ydz(Ydr arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y /\
Ydc b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(Ya4Z sys b bs tx msg fence first owns buf arr dir
(Ydz(Ydr arr)item) (proj1 Input)Prot Pair Origin Limit)as(Window & Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir & Away).
split;[exact Dir|].
intros p k c len((Seg & _) & _)Part.
destruct R as(Base & W & Wide & Content).
destruct(YgU _ _ _ _ _ _ Content Base Wide c len Part)as(L & Size & End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia)ltac:(lia) (fun q l J=>Away c len q l Part J)p k Seg);[now right|now left]. }
refine(Yi6o t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q &
(Heat & (origin & registry & regions & Group & Accounts & Private & Earlier & Slots) & Named) & IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
pose proof(YcAO t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part)as Clear.
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|Pre];[|exact(Clear c k Pre)].
destruct(YaV4 t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_ & _ & _ & _ & Apart & _).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs & RecordRange).
split;[intros c k Z;exact(Clear c k(Segs c k Z))|exact(Clear ad 24 RecordRange)].
Qed.
End QNu.

Module QOs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qn8 QnP QNu Qo7 Qaq Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

 
Theorem YdNh(s origin:S)hp registry regions out X ws bs pl msg prev(tx arr:word 64):
Yfd X origin s hp registry regions out ->
YgI s ws bs pl msg X prev ->
X(n2w 88)(w2n arr+128-88) ->w2n bs<=w2n arr ->w2n hp<=w2n tx ->
(forall c k,regions c k ->Ymb tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,YV r c k ->Ymb tx prev c k) /\Ymb tx prev ad 24.
Proof.
intros(((Group & _) & Sep & _) & Bound & _) (_ & _ & _ & _ & _ & _ & Loc & High)Front Ord Hp.
assert(Clear:forall c k,88<=w2n c ->24<=k ->w2n c+k<=w2n hp ->
(forall p len,X p len ->YS p len c k) ->Ymb tx prev c k).
{ intros c k L Wide End Apart.
unfold Ymb;split;[exact L|split;[lia|split;[lia|]]].
intros p len Part;destruct(Loc p len Part)as[(_ & E)|After].
- specialize(Apart _ _ Front);unfold YS in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart;right;lia.
- destruct(Apart p len(High p len(conj Part After)));[now right|now left]. }
split.
- intros c k Z;destruct(Bound c k Z)as(L & W & End).
refine(Clear c k L W End _);intros p len Part.
destruct(Sep p len Part)as(_ & _ & _ & A & _);exact(A c k Z).
- intros ad r Member.
destruct(Group ad r Member)as(_ & _ & (_ & (Live & _) & _) & _ & Low & Limit).
split.
+ intros c k Seg.
destruct(YHH s hp r c k Live Seg)as(Start & Width & End).
pose proof(proj1 Live)as Base.
refine(Clear c k ltac:(unfold sourceBase in Base;lia)Width End _).
intros p len Part;destruct(Sep p len Part)as(_ & _ & _ & _ & Rows).
exact(proj1(Rows ad r Member)c k Seg).
+ refine(Clear ad 24 Low(N.le_refl _)Limit _).
intros p len Part;destruct(Sep p len Part)as(_ & _ & _ & _ & Rows).
exact(proj2(Rows ad r Member)).
Qed.
End QOs.

Module Q6x.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Open Scope N_scope.

 
Local Opaque Yi guestAst evaluate.
Theorem Yi4w input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4(Ydz(Ydr arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
Yso(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
YaA sys v prev ->
(forall w0 i w q,YaA sys w0 i ->YaA en w q ->Yo6 tx i q) ->
YAj b ->
Yq0 sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix) /\Yat(YV ix)prev) ->
YbT b tx ->named_storage_index_covered b initialX ->
Ydc b bs tx buf arr msg owns initialX ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet /\YiX b hp dir registry regions initialX /\
YkA registry regions records zones /\
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
Yfd oldX prior last hp0 registry oldRegions oldPacket /\
YgI last oldWS bs oldPl oldMsg oldX prev /\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx /\
forall c k,regions c k ->(c=packet /\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbG,b)=(None,final) ->
let High:=Ydz(Ydr arr)item in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
exists seed,YFj item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first /\
exists mid,reached YbG b YbX mid /\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
Yj mid bs 32=Yj b bs 32 /\account_snapshot b mid bs tx /\
YgI mid ws bs pl(Ydr arr) (Ydz(Ydr arr)item)item /\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X /\Ydc mid bs tx buf arr msg owns X /\
exists hp0 outer sources hp old fresh warm,
Yo tailfin hp0 /\Yia tailfin tx hp0 outer sources /\
YhU tailfin hp0 sources(Ydu sources) /\
(forall w q,YaA en w q ->Yat(Ydu sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
Yf5 tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm /\
(forall row,List.In row sources ->Yas row=32 ->
Yat(YFn(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yia mid tx hp0 outer sources /\
((forall row,List.In row sources ->Yas row=32 ->w2n packet+96<=w2n(Yv row)) /\
exists last rv,evaluate(YbX,mid)=(Some(panSem.Return rv),last) /\
Yl final=Yl last /\clock final=clock last /\
(YcB b bs ->YcB last bs) /\
YnL b bs bo arr tx buf lo last /\
(forall a,YA tx 72 a ->memory last a=memory b a) /\
(Yqs mid last bs tx sources /\mark_step mid last bs tx) /\
Ykj mid last tx /\
(exists Z,Ykf last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
Ydc last bs tx buf arr msg owns Z /\YhU last hp0 sources Z /\
Ylr last bs bo buf(Ydu sources) /\
Y2a(Ydr arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\

exists next,YgI final ws bs(n2w 88) (Ydr arr)
(fun p k=>YS p k packet 96)next).
Proof.
intros owns Reg D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
exists seed;split;[exact Seed|].
refine(Yi4x input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
refine(Yi6n sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace _).
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & E & F1 & G & H & J & K & M & N1 & O & Q & R & T & V & W &
(Heat & (origin & registry & regions & Group & Accounts & Private & last & prior & hp0 & oldRegions & oldPacket & oldX & oldWS & oldMsg & oldPl & PrevGroup & Data & Front & Hp & Sub) & Named) & IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
destruct(YdNh last prior hp0 registry oldRegions oldPacket oldX oldWS bs oldPl oldMsg prev tx arr PrevGroup Data Front Order Hp)as(Earlier & Slots).
split;[|exact Slots].
intros c k Z;destruct(Sub c k Z)as[Packet|OldRegion];[now left|right;exact(Earlier c k OldRegion)].
Qed.
End Q6x.

Module Q2c.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaA QfR Qbb Qas Qyv QY QT QNj QbC QEb Qr3 Qagz QahL QMQ QtA Qa9 QbW Qx6 Qzi Qes Qix QaG QaR QN QPz Qar Qaz QsV QwS QrX QajG QqW Qad Qeu Qcb.
Open Scope N_scope.
Import QRF QaC9 Qa0n QSk QMQ QaO Qaq QY Qar QajG QtA QaG QrX QaTi Qr3 Qcb QbW Qi4 QD3 Quz QahL QQ QG QJ QtB Qeu Qac Qa4 QN QT.
Import Qa1m Qayq.

Import HostMemory.
Import QZU QwY Qvu QalG QHF QZ QEO QaFr Qn8 QGa QabC.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem Yf8c(initial b mid last final:S)ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X lo:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n tx<=w2n packet ->
YbT b tx ->
FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
Yl final=Yl last ->
YnL b bs bo arr tx buf lo last ->
(forall a,YA tx 72 a ->memory last a=memory b a) ->
Yia mid tx hp0 outer sources ->
Ykj mid last tx ->
Yqs mid last bs tx sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
Ykf last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc last bs tx buf arr msg owns X ->
YhU last hp0 sources X ->
Ylr last bs bo buf(Ydu sources) ->
Y2a(Ydr arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
exists next,YgI final ws bs(n2w 88) (Ydr arr)
(fun p k=>YS p k packet 96)next /\
YaRw mid ws bs pl(Ydr arr)tx next /\
forall(s z prev:S)ret h0 previous prior oldTx oldOwn,
Yl s=Yl final ->
reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhn prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
Ys0 prev h0 bs tx previous prior ->
Yj s bs 32=Yj prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yv br) ->
Yb0(YV br)prev s) ->
(forall q,List.In q prior ->Yas q=32 ->Yay prev h0 q ->
Yy3 prev bs(Yv q) ->
Yb0(YV q)prev s) ->
(forall q,List.In q prior ->Yay prev h0 q ->
Yat(Ydz(Ydr arr)next)q) ->
(forall h old,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay s h r) ->forall r,List.In r old ->
forall b k,YV r b k ->Yan9 h0 previous oldOwn b k) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,Ydz(Ydr arr)next c k ->R c k) /\
Yb0 R s z /\Yl w=Yl z /\Yhn w h R bs tx arr finalRows peers.
Proof.
intros owns M Order Front Small Before Fit K L T Packet Fields Name Exit(_ & Rows & _)Tx Directory Snap St Floor Pair Loop Work R Peers
(Min & w & item & W & Data & (Band & FromMid) & High).
rewrite Name in W;injection W as <-.
exists item;split.
- pose proof(YNv last final ws bs pl(Ydr arr)X item Min Exit Data)as Post.
refine(Yg1l final ws bs(n2w 88) (Ydr arr)item buf tx packet Packet _).
destruct Post as(Start & Place & Slot & Width & Header & Ready & Loc & _).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact FromMid|].
intros s z prev ret h0 previous prior oldTx oldOwn En At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks Run.
pose proof(eq_trans En Exit)as E.
pose proof(Y3y last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as Post.
pose proof(proj1(proj1 Post))as(hp & os & fs & warm & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:YbT s tx).
{ apply(Yhg b s tx Fields).
intros spec I;pose proof(YBv spec I).
transitivity(Yj last tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
destruct High as(Apart & Runtime & _).
refine(Yi6b initial mid s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X item prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks
(YKW mid s tx hp0 outer sources Directory(YCo mid last s tx E Snap)Ts)
(proj1 Post)(YyA last s bs tx buf arr msg owns X E Work)
(Yaaw mid last s bs tx sources E St)(YUe last s bs bo buf _ E Peers)
Order Front Small Before Fit OB OT K L T(Ypa last s bs _ E Rows)FieldsE
(YRe last s hp0 sources X E R)Floor Pair
(Yui last s bs tx msg fence first _ E Runtime)_ Run).
intros r I Width p k c len Hi Seg.
destruct(proj1(Apart p k Hi)c len(or_introl(ex_intro _ r(conj I(conj Width Seg)))))as[A|B];[now right|now left].
Qed.
End Q2c.

Module Q6H.
Import QBG.
Import Qy0.
Import QBr.
Import Qx6 QhO.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yi55 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
Yso(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
YaA sys v prev ->
(forall w0 i w q,YaA sys w0 i ->YaA en w q ->Yo6 tx i q) ->
YAj b ->
Yq0 sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix) /\Yat(YV ix)prev) ->
YbT b tx ->named_storage_index_covered b initialX ->
Ydc b bs tx buf arr msg owns initialX ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet /\YiX b hp dir registry regions initialX /\
YkA registry regions records zones /\
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
Yfd oldX prior last hp0 registry oldRegions oldPacket /\
YgI last oldWS bs oldPl oldMsg oldX prev /\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx /\
forall c k,regions c k ->(c=packet /\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbG,b)=(None,final) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
exists next,YgI final ws bs(n2w 88) (Ydr arr)
(fun p k=>YS p k packet 96)next /\
(forall p k,Ydz(Ydr arr)next p k ->w2n p<w2n tx ->
YV item p k) /\
(exists mid sources,reached YbG b YbX mid /\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
Yj mid bs 32=Yj b bs 32 /\YaMw b mid bs /\
Yqs mid final bs tx sources /\mark_step b final bs tx) /\
forall(s z priorState:state 64 HostMemory.HostMemory)ret h0 previous prior oldTx oldOwn,
Yl s=Yl final ->
reached Ybk en(Yh guestFn_merge_tx_into_block)s ->
Yhn priorState h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
Ys0 priorState h0 bs tx previous prior ->
Yj s bs 32=Yj priorState bs 32 ->
memaddrs s=memaddrs priorState ->be s=be priorState ->
(forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yv br) ->
Yb0(YV br)priorState s) ->
(forall q,List.In q prior ->Yas q=32 ->Yay priorState h0 q ->
Yy3 priorState bs(Yv q) ->
Yb0(YV q)priorState s) ->
(forall q,List.In q prior ->Yay priorState h0 q ->
Yat(Ydz(Ydr arr)next)q) ->
(forall h old,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay s h r) ->forall r,List.In r old ->
forall b k,YV r b k ->Yan9 h0 previous oldOwn b k) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,Ydz(Ydr arr)next c k ->R c k) /\
Yb0 R s z /\Yl w=Yl z /\Yhn w h R bs tx arr finalRows peers.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(Yi4w input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
RootSys ToEn Key Time InputOrder Sponge DirFloor Words)
as(seed & _ & mid & Site & Transport & SlotMid & StableB & MidData & X & _ & _ & _ & hp0 & outer & sources & hp & old & fresh & warm & _ & _ & _ & _ & Floor & Apart & _ & _ &
Directory & _ & last & rv & _ & Exit & _ & _ & Carry & Tx & (St & MarkStep) & Snap & (Z & Loop & WorkZ & RowZ & Peers & Payload) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ RootSys ToEn)as At.
assert(W:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YbG b _ _
(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Build))eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _).
pose proof(proj1 Ord)as BsKey.
change(w2n YF)with 2701132496 in Sponge.
destruct(Yf8c start b mid last final ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources Z lo
M ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
Name W Exit Carry Tx Directory Snap St Floor Apart Loop WorkZ RowZ Peers Payload)as(next & Data & FromMid & Finish).
exists next;split;[exact Data|split].
{ intros p k High Early;exact(proj1(FromMid item MidData p k High Early)). }
split.
{ exists mid,sources;split;[exact Site|split;[exact Transport|split;[exact SlotMid|split;[exact(proj1 StableB)|]]]];split.
- exact(Yaaw mid last final bs tx sources Exit St).
- exact(YD3 b mid final bs tx(proj2 StableB)(YD3 mid last final bs tx MarkStep(YKJ last final bs tx Exit))). }
intros s z priorState ret h0 previous prior oldTx oldOwn E Path.
exact(Finish s z priorState ret h0 previous prior oldTx oldOwn E(Yn _ _ _ _ _ _ At Path)).
Qed.
End Q6H.

Module QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ.
Import Qbx QMQ.
Import QLT QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.
Import Qx6 QhO.
Import Qus QF9 QaR.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition history_cache_origin(sys:S) (tx arr:word 64)next :=
forall w prev,YaA sys w prev ->
exists item,Yo6 tx prev item /\
forall b k,Ydz(Ydr arr)next b k ->w2n b<w2n tx ->
YV item b k.

Definition Ydzx(s:S)bs tx arr next:=
exists(priorState:S)h0 previous prior oldTx oldOwn,
Yhn priorState h0 oldOwn bs oldTx arr previous prior /\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\w2n h0<=w2n tx /\
Ys0 priorState h0 bs tx previous prior /\
Yj s bs 32=Yj priorState bs 32 /\
memaddrs s=memaddrs priorState /\be s=be priorState /\
(forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yv br) ->
Yb0(YV br)priorState s) /\
(forall q,List.In q prior ->Yas q=32 ->Yay priorState h0 q ->
Yy3 priorState bs(Yv q) ->
Yb0(YV q)priorState s) /\
(forall q,List.In q prior ->Yay priorState h0 q ->
Yat(Ydz(Ydr arr)next)q) /\
(forall h old,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay s h r) ->forall r,List.In r old ->
forall b k,YV r b k ->Yan9 h0 previous oldOwn b k).

Definition Yi4v(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev(ceiling:word 64):=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists initialX,YjJ b bs tx buf arr /\
Ybx b msg /\YAj b /\
Yq0 sys b /\
named_storage_index_covered b initialX /\
Ydc b bs tx buf arr msg owns initialX /\
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet /\YiX b hp dir registry regions initialX /\
YkA registry regions records zones /\
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
Yfd oldX prior last hp0 registry oldRegions oldPacket /\
YgI last oldWS bs oldPl oldMsg oldX prev /\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n ceiling /\
forall c k,regions c k ->(c=packet /\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix).

Definition YaOr(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev:=
Yi4v sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev tx.







Import QuY QcKo Qf3 Qbl QNI.

 
Definition Ykhs(sys:S)bs(tx arr:word 64) (Post:table_instance -> Prop) :=
forall z h0 previous prior oldTx oldOwn,
Yhn z h0 oldOwn bs oldTx arr previous prior ->
w2n h0<=w2n tx ->(Ybhk z bs arr /\Yc2C z sys bs h0 /\Ys0 z h0 bs tx previous prior) ->
Yj sys bs 32=Yj z bs 32 ->memaddrs sys=memaddrs z ->be sys=be z ->
(forall q,List.In q(previous++prior) ->Yay z h0 q ->Yb0(YV q)z sys) ->
(forall q,List.In q prior ->Yas q=32 ->Yay z h0 q ->
Yy3 z bs(Yv q) ->target_clear sys bs tx arr q ->Post q).
End QLg.

Module QAa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy QK7 Qkh Qj2 Qho QdA QuC QvU Qjf QaK Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QaQ QiT QaH QcO Qzr QJ Qlc QPM QN Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.


Import Qaa Qgd QiS Qb8 Qap QG.
Definition Ywf {F}(Live:state 64 F->Prop)(s a b:state 64 F)lower:=
exists pre pc,let y:=Yjq(dec_clock pre)b pc in
QbE.driver_prefix s pre /\live_history Live s pre /\
Yal Yap pre=true /\evaluate(YU,dec_clock pre)=(None,y) /\
Yal Yap y=true /\lower<clock y /\
a=Ybj(Ya2(dec_clock pre))pc /\
eval(dec_clock pre)(Ya7(strlit "ev")0)=Some pc /\
forall j,~YbM(dec_clock pre)y j.

Lemma Yanj(start head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8)byte precondition:
reached QG.entry_call start driver head ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->YbL start x) ->
dispatch_ready byte precondition start(lower+1) ->
Ywf Live head a b lower ->
reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->List.In(w2n op)Yfi ->evaluate(Yz,a)=(None,b) ->
w2n op=byte ->forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->precondition a ev rec.
Proof.
intros Root Heads Ready(x & pc & Prefix & Past & On & Run & Again & Time & -> & Pc & NC)Site Fetch No Writer Body Byte ev rec Ex Fr Gap.
set(y:=Yjq(dec_clock x)b pc)in *.
destruct(YaQ YI YU(dec_clock x))as(j & W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YAn(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
refine(Ready head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)
N1 N2 _ NK Pc(Yn _ _ _ _ _ _ Root Site)Body eq_refl Fetch Byte ev rec Ex Fr Gap).
intros[I _];contradiction.
Qed.
End QAa.

Module Qafa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa1 Qbj QbE Qa5 QaQ Qcy QaH QJ Qac QN Qay QiH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QiS QdM.

 
Definition YfGJ {F}(Live:state 64 F->Prop)head bs tx lower :=
forall x y,live_history Live head x ->QbE.driver_prefix head x ->
Yal Yap x=true ->Live x ->
evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<clock y ->Live y ->
account_snapshot x y bs tx.

Lemma Yae1 {F}(Live:state 64 F->Prop)head bs tx lower:
YfGJ Live head bs tx lower ->
forall x,live_history Live head x ->Yal Yap x=true ->lower<clock x ->
account_snapshot head x bs tx.
Proof.
intros Step x Hist;induction Hist as[|a b P IH Past On Run A B];intros Next Cut.
- exact(YdM head head(YcY head)bs tx eq_refl(Yja head bs tx)).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
exact(Ycb head a b bs tx(IH On ltac:(lia))
(Step a b P Past On A Run Next Cut(B Next))).
Qed.
End Qafa.

Module QaeB.
Import QAa QaHa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QnF Qafa QdM QaqX Qc6 Qar QaG Qbf QZ Qaq QY.

Import Qdi.

Definition YcLn {F}(Live:state 64 F->Prop)head bs tx lower :=
forall x y,live_history Live head x ->QbE.driver_prefix head x ->
Yal Yap x=true ->Live x ->
evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<clock y ->Live y ->
forall cost,YbM(dec_clock x)y cost ->account_snapshot x y bs tx.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition YfmP(s:state 64 F)lower :=
(YcLn L s bs tx lower) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ywf L s a b(lower-1) ->Ydx L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma Ybm9(s:state 64 F)lower:
mapped s ->YfmP s lower ->YfGJ L s bs tx lower.
Proof.
intros M(Finish & Other).
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y)ev rec);now rewrite E]]]]. }
intros pre y History Prefix On0 Before Iter Enabled Cut After.
destruct(YeF pre On0)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf s pre Prefix)
(while_body_run _ _ _ w Guard NZ Cl))as At.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(YaOu driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)
as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- destruct(YaQ YI Ybv mid)as(j & Cost).
refine(Finish pre(YcP(dec_clock pre)fin(strlit "done"))
History Prefix On0 Before Iter Enabled Cut After(12+j)_).
exists mid,fin,j;exact(conj Select(conj Done(conj Frame(conj End(conj Cost(conj eq_refl(or_introl eq_refl))))))).
- set(a:=Ybj(Ya2(dec_clock pre))pc)in *.
pose proof(Lf pre a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Origin:Ydx L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(YdM pre out(Yjq(dec_clock pre)out pc)bs tx eq_refl
(Ycb pre a out bs tx
(YdM pre pre a bs tx eq_refl(Yja pre bs tx))_)).
destruct(classic(Yer a op))as[Test|No].
2:{ assert(Edge:Ywf L s a out(lower-1)).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj Enabled(conj(N.le_lt_trans _ _ _(N.le_sub_l lower 1)Cut)(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Site Fetch No Body Cut Edge Origin La(Lf(Yjq(dec_clock pre)out pc)out eq_refl After)). }
destruct La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _ & _ & Bl & _ & _ & Gr & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YEK a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(Y1i a out bs tx hp os Dom Byte Bl _ _).
+ intros i Bound;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros q I.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as Q.
split;[exact Q|];intros b k addr Seg Cell;apply W.
destruct Q as(Lo & _ & Wide & Live).
pose proof(Ycu a hp _ _ _ _ Live Lo Wide b k Seg).
unfold YA in Cell;lia.
Qed.
End Driver.
End QaeB.

Module Qc7r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qb9 Qas QlJ Qau QeJ QaK Qa1 Qbj Qca Qcc QbQ Qaj Qc6 QbE QQ QaQ QbS Qkv Qai QcL QJ QgK QjU QV4 Qmz Ql0 QaLu Qje Qi0 QB7 Qiv QdM QeX Qaa QaR QN QG Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yggm input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybj(Ya2(dec_clock x))pc in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
reached QG.entry_call start Yz a ->lower<=clock x ->Live x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
exists ev rec root stack tail l ws kb X stamp,
YaK x ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
xinv ev rec tail l a /\Yab x ev /\Y7 a /\
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) /\
Yds stamp a bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start a U P At Past Site Time Lx Head Store.
pose proof(proj1(proj1 Head))as Bank.
destruct(proj1(proj2 Head))as(Full & Floor & Own & Order).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_ & _ & Before & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(proj1(Yir start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 Exec)as(E & Cur & _).
assert(C:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(Yhz x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill))).
assert(Chain:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns & Rt & Ch).
exists owns;exact(conj(Ya1 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct(Yj5 input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hb).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YnJ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)
as(_ & ws & old & _ & _ & _ & _ & _ & Cache & _).
assert(Init:YiP a bs pl rows n bo arr tx log buf msg fence first ws kb(YnT a((ev,rec)::tail))).
{ refine(YKY a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain ltac:(lia)Cache).
destruct(Yz0 x a bs tx msg fence first eq_refl Own)as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(YxI x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
}
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb _ a Init)as(stamp & Pin).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit Time)as Arena.
exists ev,rec,root,stack,tail,l,ws,kb,(YnT a((ev,rec)::tail)),stamp.
exact(conj C(conj Nest(conj Xa(conj Buf(conj Arena(conj Key Pin)))))).
Qed.

Lemma Ykmx input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u op owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybj(Ya2(dec_clock x))pc in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
reached QG.entry_call start Yz a ->lower<=clock x ->Live x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->YZ u bs tx msg fence first owns ->
QdM.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Kind Rt.
destruct(Yggm input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev & rec & root & stack & tail & l & ws & kb & X & stamp & C & N & Inv & Buf & Arena & Key & Pin).
exact(proj2(YgJG stamp input ctxt s0 k lower x u u pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns
D U P Site Fetch Call Low Kind eq_refl Rt(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
Store C N Inv Buf Arena Key Pin)).
Qed.
End Qc7r.

Module QdHx.
Import Qaa QaLv Qkm QaCr Qmz Qmp Qb9 QV4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qho QeD QaK Qdi Qa1 Qbj Qca Qak QbE Qa5 QaQ QbS QiT Qai QaH QcO QJ Qc7r QjU Qgd QaLw Qot Qje QkL Qlr QdM QaR QN Qk8 QG Qay Qet.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yj2c input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u(op:word 8)owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybj(Ya2(dec_clock x))pc in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
reached QG.entry_call start Yz a ->lower<=clock x ->Live x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YAs start lower ->YzN start lower ->Ymi start lower ->YiM head msg owns ->
YZ x bs tx msg fence first owns ->
~Yer a op ->List.In(w2n op)Yfi ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let y:=Yjq(dec_clock x)u pc in
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<=clock y ->(forall j,~YbM(dec_clock x)y j) ->
((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245)) ->YZ u bs tx msg fence first owns ->
QdM.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Selected Cr WarmHead Query Tx No Writer Pc y On Run Next Cut NC Kind Rt.
destruct(Yggm input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev & rec & root & stack & tail & l & ws & kb & X & stamp & C & N & Inv & Buf & Arena & Key & Pin).
destruct(YaQ YI YU(dec_clock x))as(j & W).
pose proof(YAn(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Tx
(YtT head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
destruct Kind as[IsPaid|CreateByte].
2:{ pose proof(YaGn input ctxt s0 k lower D U P WarmHead Cr head x y j At Past On Run Next Cut
(proj1(proj1 Head))W pc u op AS(NC j)N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch CreateByte Arena ev rec
(proj1 Inv)Fr Gap(Yej x a ev eq_refl Buf))as Ready.
destruct(proj1(proj2 Head))as(Full & Floor & Own & Order).
pose proof(proj1(Yir start x bs tx msg fence first Full Floor Own))as Res.
destruct(proj2 Res ev rec tail C)as(extra & Rextra & Ch).
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YfJQ stamp input ctxt s0 k lower x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call Low CreateByte Tx(proj2(proj2(proj2 Head))Past Lx a eq_refl)
Store C N Inv Buf Arena Key(YfS bs tx msg fence first x a ev eq_refl Target)
(ex_intro _ extra(conj(Ya1 x a bs tx msg fence first eq_refl extra Rextra)Ch))_ Pin)).
intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(Yn _ _ _ _ _ _ Site Hit)Eq))). }
destruct(Selected head x y j At Past On Run Next Cut(proj1(proj1 Head))W pc u op AS(NC j)N1 N2
(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch IsPaid ev rec(proj1 Inv)Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YgzD stamp input ctxt s0 k lower x u u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)IsPaid eq_refl Rt
(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
Store C N Inv Buf Arena Key(YfS bs tx msg fence first x a ev eq_refl Target)_ Pin)).
intros h AtH En pre Prefix Tpre.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yej x a ev eq_refl Buf)Arena h pre AtH En Prefix Tpre))).
Qed.
End QdHx.

Module QyK.
Import Qdi QaH Qay.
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
Import HostMemory.
Import QQB QaYQ Qbt6 Qa6Z Qakg Qa6Y Qr2 QjJ Qas Qh8 Qep Qah QU Qqa QaK Qa1 Qbj Qca Qawa QuH QGB QaD QbE QdL Qa5 QQ QaQ Qab QcO QJ Qac Qai1 QiS QA1 Qa1R Qaa QN Qih QG Qaz Qby QeY Qad Qahp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma Yi5b(start s t:S):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) ->
Yce s ->P s ->P t.
Proof.
intros Before After M0 Site Fetch Call(ev & rec & Fr & Lo & Gap & Stack)LiveS.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct LiveS as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
change(Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & _ & _ & _ & _ & Group & _).
change(w2n hp<=scratchStart)in Max.
destruct(Yauy start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(St & G & Mem).
pose proof(YQp s t _ M Fetch YdhV Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,YNi bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply Mem;[exact B|lia]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
pose proof(Ycfz s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
destruct(YdhW s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm
Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Lemma Yi5a input ctxt s0 k(s t:S) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n pl<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached QG.entry_call start Yz s ->YjQ op ->
eval s Yan=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->
Yho start pl ->Yce s ->P s ->P t.
Proof.
intros D start PL Before After M Site Test Fetch Run Digit Stack(prior & (rn & L & Facts) & Bound).
destruct(YazI input ctxt s0 k s t op pl D M Site Test Fetch Run Digit Stack)as(_ & G & _ & J & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Facts as(_ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _) & _).
change(w2n hp<=scratchStart)in Max.
assert(Keep:forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros h a Ptr Low High;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;apply W;lia. }
destruct(YbCI s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte(fun h a Ptr Low High _=>Keep h a Ptr Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Lemma Yi5h input ctxt s0 k(s t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 92)) ->Yce s ->
evaluate(Yz,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->P s ->P t.
Proof.
intros D start M0 Site Fetch(ev & rec & Fr & Lo & Gap & Stack)Call Before After(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).

pose proof Facts as(_ & _ & (h0 & o & rr & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Name & _) & _) & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YJf input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)Yz s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_ & G & Mem).
pose proof(YQp s t _ M Fetch ltac:(vm_compute;reflexivity)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->Y9b bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YRg;lia|lia]. }
destruct(YbCI s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte ltac:(intros top x Ptr;pose proof(Yc7 s hp top H Ptr)as Eq;subst top;exact(W x))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Definition Yf7D(op:word 8):Prop:=YGH(w2n op).

 
Context(head:S)(lower:N)(Live:S->Prop).
Definition Yav2(pending:word 8->Prop) :=
forall x y,live_history Live head x ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbM(dec_clock x)y j ->P y) /\
(forall pc u,let a:=Ybj(Ya2(dec_clock x))pc in
reached driver head Yz a ->evaluate(Yz,a)=(None,u) ->
Yl y=Yl u ->lower<clock u ->Yf7t x y u pc ->P a -> ~Yato a ->
forall op:word 8,eval a Yan=Some(ValWord(w2w op)) ->
Yce a -> ~Yer a op ->pending op ->P u).

Theorem YbfN input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
Yho start pl ->w2n pl<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yav2 Yf7D ->
YcTn head lower bs pl rows n bo arr tx log buf address msg fence first lo Live.
Proof.
intros D start M Visit Digit PL Before After Steps x y Past Site On Run Enabled Time Lx Ly Px.
destruct(Steps x y Past Site On Run Enabled Time Lx Ly Px)as(Child & Dispatch).
split;[exact Child|].
intros pc u a At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest.
pose proof(Yn _ _ _ _ _ _ Visit At)as Path.
destruct(classic(YjQ op))as[Test|Other].
- exact(Yi5a input ctxt s0 k a u op D PL Before After M Path Test Fetch Call Digit Stack Pa).
- destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+ unfold w2w in Fetch;rewrite Hash in Fetch.
exact(Yi5b start a u Before After M Path Fetch Call Stack Pa).
+ destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
* unfold w2w in Fetch;rewrite Load92 in Fetch.
exact(Yi5h input ctxt s0 k a u D M Path Fetch Stack Call Before After Pa).
* exact(Dispatch pc u At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest
(Yabd a op Other NotHash Not92 Rest)).
Qed.
End Simple.
End QyK.

Module Qzs.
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
Import HostMemory.
Import Qakg QbJ3 Qa6Y Qr2 Qj2 Qho Qas Qan Qbj QaD Qa5 QQ QaQ Qab Qai QJ Qac QyK Qp8 QjU QiS Qbxx Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Definition YcTp(op:word 8):Prop:=List.In(w2n op)Yfi.

 
Theorem YbfL input ctxt s0 k head lower(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjL head lower Live ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,Live x ->Base x) ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YcTp ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yf7D.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(YcTp op))as[Writer|Reader].
{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest Writer). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Yl4 a(w2n op)).
{ unfold Yl4.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YFs start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
destruct Pa as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & _ & _ & _ & Ptr & _ & Max & _) & _).
destruct(Ya7f input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_ & G & W).
pose proof(YQp a b(n2w(w2n op)) (path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))
Fetch(YdGf a _ Kind)E)as J.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(YbCI a b bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte ltac:(intros top x H Low High _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;apply W;lia)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
End Simple.
End Qzs.

Module Qanp.
Import QaqX QdM QZ QY Qaq Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qgj BBCopy Qakg Qr2 Qavd Quj QaKF QaBF Qb9 QdA Qas Qau QeJ Qan QoU QcK QaK Qbj Qcc QbQ Qc6 QaD Qa5 QQ QaQ Qab Qkv Qai QcL QJ Qac Qag QbUc Qzs QyK Qp8 QjU QiS QtY Qmz QZ6 Qje Qi0 QeX QjA Qaa QN Qar QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Definition YeyU(op:word 8):Prop:=
YcTp op /\ ~List.In(w2n op)YmA.

 
Lemma Yf7C(start x a u:S)(op:word 8):
mapped start ->reached QG.entry_call start Yz a ->
List.In(w2n op)YmA ->eval a Yan=Some(ValWord(w2w op)) ->
Yl a=Yl x ->
YbL start x ->payment_packet start bs tx msg fence first x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
Y7 x ->YdU a ->w2n log+YH<=w2n tx ->
evaluate(Yz,a)=(None,u) ->P a ->P u /\QdM.account_snapshot a u bs tx.
Proof.
intros M Site Hit Fetch Begin
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Floor & Own & Order)Store Arena Ready After Call Pa.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(Yhz x a root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E1 & R1 & Ch).
rewrite <-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(Yim x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yir start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yef(Yl x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Begin;exact Arena).

pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.
destruct(YeyT a bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))
as(addr & high & prior & Low & High & Second & Bound & Gap).
destruct Pa as(other & Live & _).
assert(addr=address).
{ pose proof Live as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.

destruct(Y7N a bs pl rows n bo arr tx log buf address msg fence first lo prior Second
(fun p J=>N.le_trans _ _ _ High(Bound p J)))as(items & Rows & Reg).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
assert(Clear:forall q,List.In q items ->Yat(YcJ a ev)q).
{ intros q I b len c k0 Part Seg.
refine(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)
b len c k0(or_introl(conj R _))Seg).
exists ev,rec;exact(conj(or_introl eq_refl)Part). }
pose proof(Ysf x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as ReservedLog.
pose proof Xa as(_ & (Act & _) & _ & L88).
pose proof(YcWW a ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items
Act L88 ReservedLog Lay After Ext Clear)as Storage.
destruct(Yub a ev Ba Aa(Ready ev(proj1(proj1(proj1 Xa)))))as(H32 & H64 & Gas & Align & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(Y3N start a u root stack ev rec tail l(w2n op)_ _ hp _ Storage
M Site Range Fetch Ma Nest Xa Ba Aa(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof(YQp a u _ Ma Fetch(YbJu _ Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
2:{ destruct Foot as(_ & _ & _ & Keep & _).
pose proof Lay as(_ & _ & _ & BT & _ & _ & _ & _ & _ & _ & Bl & _).
refine(Y1i a u bs tx hp old Dom Byte Bl _ _).
- intros i OffBound;unfold Yj;apply Keep;left;left;unfold YA.
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros q InOld.
assert(InAll:List.In q(items++(old++fresh)++warm)).
{ apply in_or_app;right;apply in_or_app;left;apply in_or_app;now left. }
split;[exact(proj1(proj1 Group q InAll))|].
intros bb len0 p Seg Cell;apply Keep;left;right;right;right;exists q,bb,len0;auto. }
destruct(Ybue a u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J Foot)as(next & (count & Result) & FloorNext).
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.
Theorem YbfK input ctxt s0 k head lower(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjL head lower Live ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YeyU ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YcTp.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(List.In(w2n op)YmA))as[InLog|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as((Bank & _) & Packet & _).
pose proof(proj1(YFs start a pre(proj1 M)Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(YlZ start pre Ycc lower M(Yad guestAst _ s0 D)U Prior eq_refl
(Yn _ _ _ _ _ _ Root(Ycf head pre Prefix))ltac:(lia))as Arena.
exact(proj1(Yf7C start pre a b op M Site InLog Fetch Eq Bank Packet
(Chains pre History On ltac:(lia))Arena Copy After E Pa)).
Qed.
End Simple.
End Qanp.

Module Qanq.
Import QdM.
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
Import HostMemory.
Import QgD Qr2 QeD Qas QlJ Qb8 Qan QaK Qbj Qcc QaD Qa5 QaQ QbS Qai QJ Qac QgK Qanp QyK QjU QiS QP7 Qot Qc7a Qje Qi0 QkL Qlr Qaa QaR QN QG QcC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QaLt QQ.
Section Self.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma Yf7F input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->
Yau x ->YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->
P s ->P t /\QdM.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Eq Sponge Before After Query Rt Cx
(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) & _ & Targets & _)Store Time Fetch Run
(prior & (rn & items & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof(Yb8 x s Eq Cx)as Links.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Eq(Store ev rec tail Chain))as Old.
assert(Entry:Yaw s ev rec)by(change(Yaw(Yl s)ev rec);now rewrite Eq).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as((_ & Top) & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof(Yu5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfS bs tx msg fence first x s ev Eq Target)as T.

destruct(Yg3L input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items
D U Prior Site Fetch Run Time Entry Fr Gap Ix T Sponge Before After Work
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Place Cache)as(((next & (count & Result) & Floor) & _) & Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.

Definition YeyV(op:word 8):Prop:=YeyU op /\w2n op<>71 /\w2n op<>93.

Theorem YbfO input ctxt s0 k head lower owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->YiM head msg owns ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\Yau x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YeyV ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YeyU.
Proof.
intros D start U Prior Root Front Before After M Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)71)as[SelfOp|Other].
2:{ destruct(N.eq_dec(w2n op)93)as[Transient|Remain].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases(conj Other Remain))). }
unfold w2w in Fetch;rewrite Transient in Fetch.
destruct Stack as(ev & rec & Fr & Small & Gap & St).
destruct Pa as(prior & (rn & items & Facts) & Bound).
destruct(proj1(YeXL input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first first(n2w 0)address lo items D M(Yn _ _ _ _ _ _ Root At)After Fr Gap Small St
(Yb8 pre a eq_refl(proj2(Tables pre Lx)))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Fetch E))as(next & (count & Result) & Floor).
exists next;split;[exists count,items;exact Result|exact Floor]. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
destruct(Tables pre Lx)as(Rt & Links).
unfold w2w in Fetch;rewrite SelfOp in Fetch.
exact(proj1(Yf7F input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query Rt Links
(Heads pre History On ltac:(lia))(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Self.
End Qanq.

Module Qzt.
Import QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import BBCopy Qr2 Qb9 Qas QlJ QeJ Qan QaK Qbj Qcc QaE QbQ Qaj QaD QbE Qa5 QQ QaQ QlB Qai QJ Qac Qag Qc67 QgK Qanq QyK Qp8 QjU QiS Qmz Qje Qi0 QA1 QeX QjA Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Definition YceF(op:N):Prop:=((op=49 \/op=63 \/op=59) \/op=60).

Lemma Yf7y input ctxt s0 k lower(head x a t:S)op(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->Yl a=Yl x ->
YceF op ->(op=60 ->YdU a) ->w2n YF<=w2n bs ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbE.driver_prefix head x ->Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,t) ->
P a ->P t /\(QdM.account_snapshot a t bs tx).
Proof.
intros D start U Prior Site Begin Kind Ready Sponge
(((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _) & _) &
(Full & Floor & Own & Order0) & _ & JournalAt)Visit Lx Store Time Fetch Run
(prior & (rn & items & Facts) & Bound).
destruct(JournalAt Visit Lx a Begin)as(_ & _ & _ & After & (e & rr0 & aa & ak & _ & _ & _ & L) & Core & _ & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(Yhz x a root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
destruct(Yir start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yef(Yl x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);rewrite Begin;exact Buf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.

destruct(Yj5 input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(YnJ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 Xa)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yzs input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as GapKey.

destruct(YflR input ctxt s0 k a t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items
D Kind Ready Ba Site U Prior Sponge Order Nest Xa R Handles(proj2 L)Fetch Run Time GapKey After Work
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) (conj Place Cache))as(((next & (count & Result) & FloorNext) & _) & Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.

Definition YeyW(op:word 8):Prop:=YeyV op /\ ~YceF(w2n op).

Theorem YbfG input ctxt s0 k head lower(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjL head lower Live ->
mapped start ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YeyW ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YeyV.
Proof.
intros D start U Prior Root Front Before After Fuel M Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(YceF(w2n op)))as[Kind|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
assert(Copy:w2n op=60 ->YdU a).
{ intro Need;exact(proj1(YFs start a pre(proj1 M)Site eq_refl
(Fuel pre Prefix On ltac:(lia)History a op eq_refl At Fetch(or_intror(or_introl Need))))). }
exact(proj1(Yf7y input ctxt s0 k lower head pre a b(w2n op)Live D U Prior Site eq_refl Kind Copy Front
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Simple.
End Qzt.

Module Qanr.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import HostMemory.
Import Qr2 Qf3 QeD Qas QlJ QeJ QzN Qan QaK Qbj Qcc QaE QbQ Qaj QaD QbE Qa5 QQ QaQ QbS Qai QJ Qac Qag QgK Qzt QbUc QyK QjU QiS Qc69 QZ6 Qot Qje Qo7 Qi0 QkL Qlr QA1 Qaa QaR QN Qar QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section LoadRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma Yf7B input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->

YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbE.driver_prefix head x ->Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
P s ->P t /\QdM.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _) & Keys) &
(Full & _) & Targets & JournalAt)Visit Lx Store Time Fetch Run Pa.
destruct(JournalAt Visit Lx s Begin)as(_ & _ & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & _ & Links & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order & ws & item & WS & Work & Floor & _ & Place & Cache & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfS bs tx msg fence first x s ev Begin Target)as T.
destruct(YeyT s bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))
as(addr & high & prior & Low0 & High & Second & Bound & Apart).
destruct Pa as(other & Was & _).
assert(addr=address).
{ pose proof Was as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.

destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first high prior Second Bound)as(inner & Prev & Reg).
pose proof Old as((w & i & Gaps & _ & OldCache & _) & Loc & _).
pose proof(proj1 Cache)as Curr.
destruct(live_cache_unique s ws item w i Curr OldCache)as(-> & ->).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (h & os & fs & hot & Lay) & _ & Ext & _) & _).
assert(Inner:forall r,List.In r inner ->Yat(YV item)r).
{ intros r I b len c size Part Seg.
pose proof(proj1(YBL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first inner r Ext I h os fs hot Lay))as Rq.
destruct(N.lt_ge_cases high(w2n b+len))as[Large|Small].
- exact(Apart h r(proj1 Lay)Rq(Reg r I)b len c size
(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Curr Part)))))Seg).
- left;pose proof(Bound _(Reg r I))as Min.
pose proof(proj1(YHH s h r c size Rq Seg));lia. }
destruct(Ygka input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
ws item kb first(n2w 0)address high inner D Site Fetch Run X Fr Gap(proj2 L)U Prior Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After
(conj Place Cache)Prev Gaps(Loc ws item Curr)Inner)as(Snap & (next & (rn & Data) & Fl) & _).
split;[|exact Snap].
exists next;split;[exists rn,inner;exact Data|intros q J;exact(N.le_trans _ _ _ High(Fl q J))].
Qed.

Definition YeyX(op:word 8):Prop:=YeyW op /\w2n op<>84.

Theorem YbfJ input ctxt s0 k head lower owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->
(forall x,Live x ->YZ x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YeyX ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YeyW.
Proof.
intros D start U Prior Root Front Before After Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)84)as[LoadOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj1(Yf7B input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End LoadRows.
End Qanr.

Module Qc7s.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Import QbCW QbSG Qbzh Qv2 QbGl QbfZ Qh8 Qep QaWO QbE Qbj Qa5 Qca QaQ Qa1 QgZ.
Import panLang.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QbNZ QbCV Qqr Qr9 Qx9 QboX Qbh.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QbU QpY Qh8 Qkc QaN Qce Qah Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Import Qa1R QbXw Qoc QGF QcO QIh.
Import QbN3 QyC QbfZ.
Import Qa3 Qae QU.
Import panSem.
Import Qax Qct Qcu Qlb QbO QfC Qf1 Qao QaS QJ Qaf QN QT Qdy.
Import lemmas.
Import Qawn QaIk Qcrx Qaz2 QbNy QdP Qcr QpD Qatr Qdl QlG Qab QnG QQ.
Import Qdw QbO QkR QG.
Import Qk0 QcA Qbw.
Import QaN QcI Qdg Qct Qn3 Qao QiB Qax Qaw.
Import Qcu QbL Qae.
Import QN QT QJ Qaf.
Import list.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qlb Qax Qcu QaIk QEl.

 
Definition YdWC(p:prog 64):bool:=QEl.invokes_name(strlit "set_storage")p.

Local Example driver_storage_heap_checks:
YjK[]driver=true /\YhO driver=true /\
excludes_site YlV Yl9 driver=true /\
List.forallb(YaE YdWC writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem Yiyp {F}(en s:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
reached driver en p s ->YdWC p=true ->
YaG floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct driver_storage_heap_checks as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached driver en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(Ym0 driver en floor Code NoReset YdWC
Table Marks Pure Alloc p s Site Observer).
Qed.
End Qc7s.

Module Qzw.
Import QdM QTD QaA.
Import Qanr QyK QAa QiS FirstDirectRows Qgd Qa5 Qbj Qac Qai1 QiT.
Import Qao Qa3 Qad Qc7s Qaa.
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
Import HostMemory.
Import Qr2 QeD Qb9 Qas Qc7s Qb8 QeJ Qan QoU QaK Qap Qcc QaE QbQ Qaj QaD QbE QQ QaQ QbS Qai Qsl QJ Qac Qag QjU Qmz Qot Qje Qi0 Qa3l QkL Qlr QA1 QaS QaG QaR QN QG Qsq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section StoreRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma Yf7G input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->

YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbE.driver_prefix head x ->Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
code head=Yi ->YaG lo(globals head) ->
reached driver head Yz s ->
(forall p r,Yaw s p r ->YG p ->w2n r+104<=w2n p ->Ywo lower s p r) ->
Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
P s ->P t /\QdM.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _) & Keys) &
(Full & Stack & Owned & _) & Targets & JournalAt)Visit Lx Store Time Fetch Run Code Alloc At Cells EndTables Pa.
destruct(JournalAt Visit Lx s Begin)as(_ & _ & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & _ & Links & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfS bs tx msg fence first x s ev Begin Target)as T.

pose proof(proj1(Yir start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yk0 x s bs tx msg fence first _(f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
refine(proj1(Yhdc input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak address lo
D Site Fetch Run X Fr Gap(proj2 L)U Prior Links T Time(Cells ev rec(proj1 X)Fr Gap)Buf Before GapKey After
Old _ Res Sponge EndTables _ Pa)).
- destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros h site u args Handler Lex Here q Ptr.
assert(Mark:YdWC site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Yiyp head u lo site Code Alloc
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Handler(Yac _ _ _ _ Lex)))Mark)
as(top & Pt & Enough & _).
unfold Yo in Ptr;rewrite Ptr in Pt;now injection Pt as <-.
Qed.

Definition Yf7E(op:word 8):Prop:=YeyX op /\w2n op<>85.

Theorem YbfP input ctxt s0 k head high owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
code head=Yi ->YaG lo(globals head) ->
YiM head msg owns ->Yp0 start lower ->
(forall x,Live x ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
(forall x,Live x ->YZ x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yf7E ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YeyX.
Proof.
intros D start lower U Prior Root Front Before After Code Alloc Query Light Runtime Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)85)as[StoreOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:Ywf Live head a b high).
{ destruct Actual as(-> & Pc & NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_ & _ & _ & _ & _ & Ready & _).
pose proof(Yanj start head a b Live high op 85 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1 Cases))))E StoreOp)as Cells.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj1(Yf7G input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E
Code Alloc At Cells(Yhy y b _ _ _ _ _ _ _ _ _ _ _ _(Runtime y Ly)
(f_equal(@memory 64 _) (eq_sym F))(f_equal(@globals 64 _) (eq_sym F))
(f_equal(@memaddrs 64 _) (eq_sym F))(f_equal(@be 64 _) (eq_sym F)))Pa)).
Qed.
End StoreRows.
End Qzw.

Module Qam2.
Import QxE QdM.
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
Import HostMemory.
Import Qgj Qr2 Quj Qho QeD Qb9 Qas QlJ Qfq Qb8 QeJ Qan QoU QaK Qbj Qap Qcc QaE QbQ Qaj QaD Qk4 QbE Qa5 QQ QaQ QbS Qab Qkv QlB Qai Qsl QJ Qac Qag QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qot Qje Qi0 Qiv QkL Qlr Qaa QaR QN QG QpW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section DestroyRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma Yf7A input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->

YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbE.driver_prefix head x ->Live x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yan=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->
(forall p r,Yaw s p r ->YG p ->w2n r+104<=w2n p ->Yvt s p r) ->
P s ->P t /\account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _) & Keys) &
(Full & Stack & Owned & _) & Targets & JournalAt)Visit Lx Store Time Fetch Run Cells Pa.
destruct(JournalAt Visit Lx s Begin)as(_ & _ & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & Links & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfS bs tx msg fence first x s ev Begin Target)as T.

pose proof(proj1(Yir start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yk0 x s bs tx msg fence first _(f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.

pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(proj2(Yir start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hb).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(Ca:YaK s ev rec tail).
{ destruct Chain as(Ev0 & Cur0 & Sp).
pose proof(f_equal(@globals 64 _)Begin)as G;change(globals s=globals x)in G.
unfold YaK;rewrite G;exact(conj Ev0(conj Cur0(Yim x s ev rec _(f_equal(@memory 64 _)Begin)Sp))). }
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(_ & item & addr & inner & Place & Gaps & Loc & High & Rows & Sep).
assert(addr=address).
{ pose proof Rows as(_ & (_ & _ & _ & (top & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Pa as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(Ydzj s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Pa)
as(keep & Start & Sub).
assert(Writers:YbRM s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep Yz s lower).
{ refine(Yeoq input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address keep lo
D U Prior Site Fetch Run Time Layout(proj2(proj2(proj2 L)))T Journal(Cells ev rec(proj1 X)Fr Gap)Before After Ca Nest X Ptr Buf Res
(Ysf x s bs tx msg fence first ev Begin Log)Work Loc _ _).
- intros q I d size b len[Pkt|Part]Seg.
+ apply(Sep q(Sub q I)d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+ exact(Sep q(Sub q I)d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep Before After
Yz s t lower ev rec(path_mapped _ _ _ _ M Site) (proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap
(Ycz s ev rec(proj1 X))ltac:(rewrite Run;exact Time) (conj Start Place)Writers Run)
as(((reg & (count & Result) & Floor) & _) & Snap).
split;[|exact Snap].
exists reg;split;[exists count,keep;exact Result|exact Floor].
Qed.

Definition Ydzp(op:word 8):Prop:=List.In(w2n op)Ynv.

Theorem YbfI input ctxt s0 k head high owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->Yp0 start lower ->
(forall x,Live x ->YZ x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Ydzp ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yf7E.
Proof.
intros D start lower U Prior Root Front Before After Query Light Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)255)as[DestroyOp|Other].
2:{ refine(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest _).
destruct Cases as(((((Writer & NotLog) & N71 & N93) & NoAccount) & N84) & N85).
unfold YcTp,Yfi in Writer;unfold YmA in NotLog.
unfold Ydzp,Ynv;unfold YceF in NoAccount.
cbn[List.In]in Writer,NotLog|-*.
clear - Writer NotLog N71 N93 NoAccount N84 N85 Other.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|exfalso;apply NoAccount;rewrite <-W;solve[auto 6]|tauto]|]);contradiction. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:Ywf Live head a b high).
{ destruct Actual as(-> & Pc & NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_ & _ & Ready & _).
pose proof(Yanj start head a b Live high op 255 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1(proj1 Cases)))))E DestroyOp)as Cells.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj1(Yf7A input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Cells Pa)).
Qed.
End DestroyRows.
End Qam2.

Module QanL.
Import QAa QaHa.
Import Qdi QaH Qay.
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
Import HostMemory.
Import QQB QaYQ Qbt6 Qa6Z Qakg Qa6Y Qr2 QjJ Qas Qh8 Qep Qah QU Qqa QaK Qa1 Qbj Qca Qawa QuH QGB QaD QbE QdL Qa5 QQ QaQ Qab QcO QJ Qac Qai1 QiS QA1 Qa1R Qaa QN Qih QG Qaz Qby QeY Qad Qahp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Open Scope N_scope.

Import QnF Qafa QdM QaqX Qc6 Qar QaG Qbf QZ Qaq QY.

Import QaA QaeB QTD Qa6Y.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yfml(s:S)lower :=
(YcLn L s bs tx lower) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->YGH(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ywf L s a b(lower-1) ->Ydx L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma Ybm6 input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
Yho start pl ->w2n pl<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n tx ->
(forall b k,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->
Yfml head lower ->
YfmP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M0 Visit Digit PL Key KeyGap LogEnd Sub(Finish & Other);split;[exact Finish|].
intros s t op At Fetch Miss Call Cut Edge Origin Seed Done.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
destruct(classic(YjQ op))as[Test|No].
- destruct(YazI input ctxt s0 k s t op pl D M0 Site Test Fetch Call Digit(proj2 Seed))as(_ & _ & _ & _ & W).
refine(Y3D s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ _;apply W;lia.
- pose proof(proj2 Seed)as(ev & rec & Fr & Lo & Gap & Stack).
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+ unfold w2w in Fetch;rewrite Hash in Fetch.
destruct(Yauy start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(_ & _ & Mem).
refine(Y3D s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x _ End Away _;apply Mem;[exact Away|lia].
+ destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
2:{ exact(Other s t op At Fetch Miss No NotHash Not92(Yabd s op No NotHash Not92 Miss)Call Cut Edge Origin Seed Done). }
unfold w2w in Fetch;rewrite Load92 in Fetch.
destruct(YJf input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)Yz s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_ & GlobalsKept & Mem).
refine(Y3D s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YRg;lia|lia].
Qed.
End Readers.
End QanL.

Module Qafl.
Import QaeB.
Import QAa QaHa.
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
Import HostMemory.
Import Qakg QbJ3 Qa6Y Qr2 Qj2 Qho Qas Qan Qbj QaD Qa5 QQ QaQ Qab Qai QJ Qac QyK Qp8 QjU QiS Qbxx Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QanL QnF QdM QTD QcU QcC QgD QcO QjJ QaK Qa1 Qaf QaA QY Qic QU.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yfmb(s:S)lower :=
(YcLn L s bs tx lower) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ywf L s a b(lower-1) ->Ydx L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma Ybm4 input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
(forall p k,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p k ->owns p k) ->
YjL head lower L ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
Yfmb head lower ->
Yfml bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root Front Sub Fuel Heads(Finish & Other);split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Cases E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)Yfi))as[Writer|Reader].
{ exact(Other a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done). }
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Yl4 a(w2n op)).
{ unfold Yl4.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YFs start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & _).
destruct(Ya7f input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max(proj2 Seed)Kind Fetch E)
as(_ & _ & W).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
refine(Yaf9 a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros top addr H Lo End _ _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;apply W;lia.
Qed.
End Readers.
End Qafl.

Module QafF.
Import QaeB.
Import QdHx Qur.
Import Qc7r Qca Qdi.
Import Qam2.
Import Qzw QAa Qgd QaS QaG Qas.
Import Qanr.
Import Qzt Qcf BBCopy.
Import Qanq QkL.
Import QcwA QZ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qgj BBCopy Qavd Quj QaKF QaBF Qb9 QdA Qau QeJ QoU QcK Qcc QbQ Qc6 Qkv QcL Qag QbUc Qzs QtY Qmz QZ6 Qje Qi0 QeX QjA Qar Qaw.
Import Qakg QbJ3 Qa6Y Qr2 Qj2 Qho Qas Qan Qbj QaD Qa5 QQ QaQ Qab Qai QJ Qac QyK Qp8 QjU QiS Qbxx Qaa QN QG Qad.
Import QanL QnF QdM QTD QcU QcC QgD QcO QjJ QaK Qa1 Qaf QaA QY Qic QU.
Import Qafl Qanp QuV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yhus(s:S)lower :=
(YcLn L s bs tx lower).

Lemma Ybm3 input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n log+YH<=w2n tx ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->YiM head msg owns ->
YjL head lower L ->
1<=lower ->Yp0 start lower ->YXS start lower ->code head=Yi ->YaG 0(globals head) ->
(forall x,L x ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
Yhus head lower ->
Yfmb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root After Sponge Before Query Fuel Pos Light LaunchReady Code Alloc Runtime Heads Chains Finish;split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)YmA))as[InLog|Nonlog].
2:{ destruct(N.eq_dec(w2n op)93)as[Tstore|Not93].
2:{ destruct(N.eq_dec(w2n op)71)as[SelfOp|Not71].
2:{ destruct(classic(YceF(w2n op) \/w2n op=84 \/w2n op=85 \/w2n op=255))as[Read|Rest].
2:{ assert(Launch:List.In(w2n op)Ynv).
{
clear - Writer Nonlog Not71 Not93 Rest.
unfold Yfi in Writer;unfold YmA in Nonlog.
unfold YceF in Rest;unfold Ynv.
cbn[List.In]in Writer,Nonlog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply Nonlog;tauto|exfalso;apply Rest;rewrite <-W;solve[auto 9]|tauto]|]);contradiction. }
assert(CallKind:(w2n op=244 \/w2n op=250) \/ ((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245))).
{ clear -Launch;unfold Ynv in Launch;cbn[List.In]in Launch;intuition congruence. }
destruct Edge as(pre & pc & Prefix & History & On & Iter & Again & Bound & Eq & Pc & NC).
pose proof(evaluate_clock _ _ _ _ E)as Le.
assert(Frame:Yl a=Yl pre)by(rewrite Eq;reflexivity).
assert(Cut:lower<=clock pre)by(rewrite Eq in Le;change(clock b<=clock pre-1)in Le;lia).
assert(AtPre:L pre).
{ destruct Seed as((Heap & Links) & e & r & Fr & Small & Gap & Stack).
split;[split|].
- exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Frame)Heap).
- exact(Yb8 a pre(eq_sym Frame)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya0(Yl pre)e r);now rewrite <-Frame. }
subst a.
destruct CallKind as[Kind|Kind].
2:{ destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first L Root
(fun z Hz=>ex_intro _ owns(conj(proj1(proj1(proj1 Hz)))Query)))as(Selected & Cr & WarmHead & _).
exact(Yj2c input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b op owns
D U Prior Root Prefix(Yn _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut)
(Chains pre History On Cut)Fetch E ltac:(lia)Selected Cr WarmHead Query(proj1(proj1(proj1 AtPre)))
Miss Writer Pc On Iter Again ltac:(lia)NC Kind(proj1(proj1(proj1 Done)))). }
exact(Ykmx input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b(w2n op)owns
D U Prior Root Prefix(Yn _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut)
(Chains pre History On Cut)Fetch E ltac:(lia)Kind(proj1(proj1(proj1 Done)))). }
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev & rec & tail & root & stack & Exec & Nest & Spill & _) & _) & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
assert(AtPre:L pre).
{ destruct Seed as((Heap & Links) & e & r & Fr & Small & Gap & Stack).
split;[split|].
- exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap).
- exact(Yb8 a pre(eq_sym Eq)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya0(Yl pre)e r);now rewrite <-Eq. }
destruct Read as[Read|[LoadOp|[StoreOp|DestroyOp]]].
4:{ destruct Light as(_ & _ & Ready & _).
replace lower with(lower-1+1)in Ready by lia.
pose proof(Yanj start head a b L(lower-1)op 255 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E DestroyOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj2(Yf7A bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
Cells(ex_intro _ prior(conj Live Floor)))). }
3:{ destruct Light as(_ & _ & _ & _ & _ & Ready & _).
replace lower with(lower-1+1)in Ready by lia.
pose proof(Yanj start head a b L(lower-1)op 85 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E StoreOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj2(Yf7G bs pl rows n bo arr tx log buf address msg fence first 0 input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
Code Alloc At Cells(Runtime b Done) (ex_intro _ prior(conj Live(fun _ _=>N.le_0_l _))))). }
2:{ unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj2(Yf7B bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
(ex_intro _ prior(conj Live Floor)))). }
assert(Copy:w2n op=60 ->YdU a).
{ intro Need;exact(proj1(YFs start a pre(proj1 M)
(Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Need))))). }
exact(proj2(Yf7y bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b(w2n op)L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Read Copy Sponge
Active Prefix AtPre Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite SelfOp in Fetch.
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev & rec & tail & root & stack & Exec & Nest & Spill & _) & _) & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
destruct Seed as((Heap & Links) & _).
pose proof(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap)as Reg.
exact(proj2(Yf7F bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1 Reg) (Yb8 a pre(eq_sym Eq)Links)Active Store ltac:(lia)Fetch E
(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite Tstore in Fetch.
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
destruct(Heads pre History On ltac:(lia))as(((ev & rec & tail & root & stack & Exec & Nest & Spill & _) & _) & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
destruct(Y7N a bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(items & Rows & _).
destruct Seed as((_ & Links) & e & r & Fr & Small & Gap & Stack).
exact(YlDF input ctxt s0 k a b e r bs pl rows n bo arr tx log buf msg fence first first
(n2w 0)address lo items D M(Yn _ _ _ _ _ _ Root At)After Fr Gap Small Stack Links Rows Fetch E). }
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On ltac:(lia))as((Bank & _) & Packet & _).
pose proof(proj1(YFs start a pre(proj1 M)Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(YlZ start pre Ycc lower M(Yad guestAst _ s0 D)U Prior eq_refl
(Yn _ _ _ _ _ _ Root(Ycf head pre Prefix))ltac:(lia))as Arena.
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
exact(proj2(Yf7C bs pl rows n bo arr tx log buf address msg fence first lo start pre a b op
M Site InLog Fetch Eq Bank Packet Store Arena Copy After E(ex_intro _ prior(conj Live Floor)))).
Qed.
End Readers.
End QafF.

Module QbgV.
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
Import Ql0 Qiv QIf Qr2 Qar Qas.
Open Scope N_scope.

Section Pin.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=F)).

Lemma Yf71 s ws kb X:
w2n tx<=lo ->YiP s bs pl rows n bo arr tx log buf msg fence first ws kb X ->P s ->
exists item,Yds(item,(lo,address))s bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Low(RT & item & addr & inner & Cache & Gaps & Disjoint & High & Rows & Away)Prior.
assert(addr=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(Ydzj s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
exists item;split;[exact RT|].
exists item,address,keep;refine(conj Cache(conj Gaps(conj Disjoint(conj High(conj _(conj _(conj eq_refl eq_refl))))))).
- unfold Yss;cbn[fst snd];now rewrite N.max_r.
- intros q I;exact(Away q(Sub q I)).
Qed.

Lemma Yf8k t ws kb X item:
Yds(item,(lo,address))t bs pl rows n bo arr tx log buf msg fence first ws kb X ->P t.
Proof.
intros(_ & it & addr & keep & _ & _ & _ & _ & (reg & (count & Result) & Floor) & _ & _ & Eq).
change(addr=address)in Eq;subst addr.
exists reg;split;[exists count,keep;exact Result|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_r _ _) (Floor ptr Registered)).
Qed.
End Pin.
End QbgV.

Module QanM.
Import Qdi QaH Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qgj Qo3 BBCopy BBPc Qkh Qho Qas QdI Qau QeJ Qan QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ Qaj Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab Qai QcL QaH QcO Qsl QJ Qac Qag QaL3 QjU QiS Qgd QaJm QavV Qs3 Qmz QaL4 Qje Qi0 QayE QaBb Qvw QaJn QaJo QkL QaLt QayV Qaa QaG QaR QN QG Qay Qaz QcC.
Import QaIX QV4 QqV Quj QvZ QlB QpW Qkv QiD Qte Qot QeD Qlc QuO.
Import QaEk Qur Qamy Qiv QaFp Qlr QoU Qj9.
Import QeX QaLu.
Import QaCr QaLv QaLw Qk8 Qet.

Import Ql0 Q2T.
Import QvV QbgV QyK Qam2 Qai1 Qr2 QAa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition Yf7z(head:S)(lower:N)(Live:S->Prop):=
forall x y,live_history Live head x ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbM(dec_clock x)y j ->P y).

Theorem YbfH input ctxt s0 k head high owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n tx<=lo ->
YiM head msg owns ->YXS start lower ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->Yf7z head lower Base ->
Yav2 bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Ydzp.
Proof.
intros D start lower U Prior Root Floor Query LaunchReady Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
split;[exact(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)|].
intros pc b a At E F CutEnd(End & Pc & NC)Pa Miss op Fetch Stack Rest Cases.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Heads pre History On ltac:(lia))as Head.
assert(Old:YqW start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct(proj1(proj2 Head))as(Full & St & Own & Order).
exact(conj Full(conj St(conj Own(conj Order(Chains pre History On ltac:(lia)))))). }
assert(Writer:List.In(w2n op)Yfi).
{ clear - Cases;unfold Ydzp,Ynv in Cases;unfold Yfi.
cbn[List.In]in Cases|-*;tauto. }
destruct(YaQ YI YU(dec_clock pre))as(j & W).
destruct(Ydsr input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first owns Live
D Root U Prior Query Tables LaunchReady pre y j Prefix On Run Enabled(N.lt_le_incl _ _ Time)W Lx Ly Old Head
pc b op(NC j)Pc(Yn _ _ _ _ _ _ Root At)Fetch E End Rest Writer Cases)
as(_ & _ & ws & kb & X & Bundle & Preserve).
destruct(Yf71 bs pl rows n bo arr tx log buf address msg fence first lo a ws kb X Floor Bundle Pa)as(item & Pin).
exact(Yf8k bs pl rows n bo arr tx log buf address msg fence first lo b ws kb X item(Preserve _ Pin)).
Qed.
End Launch.
End QanM.

Module Qan7.
Import QaeB QdM.
Import Qaf.
Import Qdi QaH Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qgj BBCopy BBPc Qkh Qho Qas QdI Qau QeJ Qan QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ Qaj Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab Qai QcL QaH QcO Qsl QJ Qac Qag QaL3 QjU QiS Qgd QaJm QavV Qs3 Qmz QaL4 Qje Qi0 QayE QaBb Qvw QaJn QaJo QkL QaLt QayV Qaa QaG QaR QN QG Qay Qaz QcC.
Import QaIX QV4 QqV Quj QvZ QlB QpW Qkv QiD Qte Qot QeD Qlc QuO.
Import QaEk Qur Qamy Qiv QaFp Qlr QoU Qj9.
Import QeX QaLu.
Import QaCr QaLv QaLw Qk8 Qet.

Import Ql0 Q2T.
Import QvV QbgV QyK Qam2 Qai1 Qr2 QAa.
Import QanM Qc7h Qccy QuV QiT Qo3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(YgG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Theorem YbfM head lower(Live:S->Prop)start:
mapped head ->w2n tx<=lo ->
YdL9 start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
Yf7z bs pl rows n bo arr tx log buf address msg fence first lo head lower Live.
Proof.
intros M Floor Actions Heads Chains x y History Prefix On Run Enabled Time Lx Ly Px j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(YXC x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Px). }
destruct(YaQ YI YU(dec_clock x))as(cost & Work).
pose proof(YN _ _(proj1 M)_ _(Ycf head x Prefix))as Code.
pose proof(YDe(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:YqW start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full & St & Own & Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)
as(_ & _ & _ & ws & kb & X & Bundle & Preserve).
destruct(Yf71 bs pl rows n bo arr tx log buf address msg fence first lo x ws kb X Floor Bundle Px)as(item & Pin).
destruct(Preserve _ Pin)as(w & k & Y & Post).
exact(Yf8k bs pl rows n bo arr tx log buf address msg fence first lo y w k Y item Post).
Qed.
Theorem Ybsv head lower(Live:S->Prop)start:
mapped head ->
YdL9 start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
YcLn Live head bs tx lower.
Proof.
intros M Actions Heads Chains x y History Prefix On Lx Run Enabled Time Ly j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(YdM x x y bs tx Same(Yja x bs tx)). }
destruct(YaQ YI YU(dec_clock x))as(cost & Work).
pose proof(YN _ _(proj1 M)_ _(Ycf head x Prefix))as Code.
pose proof(YDe(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:YqW start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full & St & Own & Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)
as(_ & _ & Snap & _).
exact Snap.
Qed.

End Launch.
End Qan7.

Module Qan8.
Import QcO.
Import Qta.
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
Import QaA QcH Q8w QbR Qas QT QU Qb7 Qk7 Qbj QaE QaD QbE Qa5 QaQ Qcy Qai QeG QJ QaW Qac Qv0 QgK QeW Qaj1 QiS Qs3 Qje Qa7k Qcl Qft QcY Qaa QN QaaO QG Qaz QcC.
Import Qb9.
Import Qai1 QZd Q2l Qr2 QQ Qag QcP.
Import Qaj Qab Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YcoX input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x(packet:word 64) (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->
YcR launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycq launch driver head ->
w2n cell+8<=w2n bs ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->
live_history Live head x ->Yal Yap x=true ->lower<clock x ->
(forall a,Live a ->Yce a) ->
(forall address,YFl head tx log address ->
YcTn head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live) ->
forall t before,Yanl x t before bs pl rows n bo arr tx log buf msg fence first ->
Yso(w2n packet+96)t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Base Before Hist On Time Placed Edges t before Get.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Seed:exists address,YFl head tx log address).
{ refine(Yfdd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
intros depth dispatch ended v.
exact(Yey0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address & Seed).
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tm:lower<=clock launch).
{ pose proof(YaN _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YC QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S B E L;exact(U p x0 f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(P tag x0 sp fp S ltac:(lia))).
destruct(YbtJ input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U1 P1 Entry Tm Active Group Call)as(en & mid & rv & h & last & result & _ & _ & _ & Visit & _ & _ & _ & Tables).
pose proof(YVj sys h head(YN _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ Site Visit)(Yn _ _ _ _ _ _ Site Head))as Eq;subst h.
pose proof(YcIr bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)
(Tables Quiet) (fun _ _ H=>H)Base Seed)as Init.
apply Get;exists address.
exact(YcTo head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry Head))Base Before(proj1(proj2(proj2 Seed))) (proj1(proj2 Seed))
Init Placed(Edges address Seed)x Hist On Time).
Qed.
End Qan8.

Module Q7r.
Import QYS.
Import QUD.
Import QuY.
Import QZl.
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
Import Qc4 QcH QbM QdJ Qjj QbW Qac QjG QN Qaq Qar Qad Qcb.
Open Scope N_scope.
Import QqZ Qew QcX.
Definition YcTk(u:state 64 HostMemory.HostMemory)bs arr :=
Yb0K u bs arr /\exists dir,Ylq u dir /\
((forall buf tab,FLOOKUP(globals u)Ybz=Some(ValWord buf) ->
FLOOKUP(globals u)(Yae true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
YcHE u u bs arr) /\
(forall buf,FLOOKUP(globals u)Ybz=Some(ValWord buf) ->
forall hp w q,Yo u hp ->YbR u hp w q ->YiD bs buf q).


Lemma Yi46(u v:state 64 HostMemory.HostMemory)bs arr:
Yl v=Yl u ->YcTk u bs arr ->YcTk v bs arr.
Proof.
intros Frame(Saved & dir & Layout & Header & Order).
split;[exact(YeyY u v bs arr Frame Saved)|].
exists dir;split;[exact(Ybol u v dir Frame Layout)|split].
{ intros Bound;refine(YeaT u v u v bs arr Frame _ _).
- now rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u).
- apply Header.
intros buf tab;specialize(Bound buf tab).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Bound;exact Bound. }
intros key Name hp w q.
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Name.
change(Yo(Yl v)hp ->YbR(Yl v)hp w q ->YiD bs key q).
rewrite Frame;exact(Order key Name hp w q).
Qed.
End Q7r.

Module Q4P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import QnF Qc6.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

 
Theorem Yag1(s:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
L s ->YYj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
forall x,QbE.driver_prefix s x ->Yal Yap x=true ->lower<=clock x ->
live_history L s x /\L x.
Proof.
intros M Owned Room Init(Finish & Other)iterState Past.
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y)ev rec);now rewrite E]]]]. }
induction Past as[|pre y Prefix IH On0 Iter];intros On Cut.
- split;[exact(Yb0H L s)|exact(Lf s(YcY s)eq_refl Init)].
- destruct(YeF _ On0)as(w0 & Guard0 & NZ & Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(IH On0 ltac:(lia))as(History & Old).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Ycf s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
enough(NextLive:L y)by exact(conj(history_next L s pre y History Prefix On0 Iter Old(fun _=>NextLive))NextLive).
destruct(Ya5x driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
+ assert(Origin:Ydx L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z & [Stop|Next]).
* exfalso;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
* eapply(Lf fin);[reflexivity|exact Next].
+ set(a:=Ybj(Ya2(dec_clock pre))pc)in *.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Origin:Ydx L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(Yer a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YEK a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[exact(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
eapply(Lf out);[reflexivity|exact Next].
Qed.
End Driver.
End Q4P.

Module Q4x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qh8 Qep QIh QU QaPc QiR QaK Qa1 QQ QcQ QaQ Qab QcO Qcwz QnF QcMc Qlv QcU Qic QaH5 Qaa QN QcC.
Import QsC QMf QyC.
Import Qpa.
Import Qaoh.
Import Qi0 QaGD QdI.
Import Qac.
Import QhX.
Import QaXc QbC QaA Qas.
Import Qa0q.
Import Qgp QaIY QaFq QuV Qaoq.
Import Qbl8 QPb QG7 QJ Qao.
Import QaE Qano.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

 
Definition YaBA(s:state 64 F)lower:=
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<=clock b ->Ydx L s a lower ->L a ->
forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->lower<=clock ep ->
forall frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames ->
Yx0 a dir(w2n tx).

Theorem YaV1 s lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbH bs tx log bo arr floor ->
(forall a,Ydx L s a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
YaBA s lower ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YD4 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
YeQM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
YYj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Cover Bounds Storage Sites Publish(Child & Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga & Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(YafT a b Done E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(Storage a Origin)as(frames & Head).
pose proof(Sites a b At Done E Cut Origin(conj Ga Sa)ep Epi Time frames Head)as Keep.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:YjE a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]. }
exact(Yb0I bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi
(Ya40 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(Ya4A bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- split;[|left;exact(Yatr ep b Run)].
exact(YdLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b
(YP _ _ _ _ Epi Ma)Owned Room Run Ge).
- assert(Restore:YaOv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfB).
{ intros q args site ls rt rv z Hit Here Enter call Ev TimeZ Reg Lnk Different.
pose proof(Ybsw bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed.
destruct Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:YD ep ev).
{ unfold YD;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Ybsy bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YP _ _ _ _ Epi Ma)Bounds Seed
(YaaV ep site call eq_refl(@Ybo7 F ep ev q site args(YP _ _ _ _ Epi Ma)Ae Fr Hit Here))). }
assert(Names:Ybt a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(YaQc a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfB ep Path(Publish a At Names))as All.
exact(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path
(Ydzk ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfB(YP _ _ _ _ Epi Ma)Cover Room Bounds Restore)All).
Qed.
End Driver.
End Q4x.

Module Qa7t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QT QU QbC Qiu Qan QQ QcQ Qab Q58 QJ QaW Q2p Qub QcU Qic QaH5 Qh5 Qb4s Qaa QIP QG Qad QcC Qae.
Import Qdp.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YgCw:=
forall call site fin hp ptr len value,
reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key /\Yb5 20 owns key) ->reached(Yh guestFn_set_code)call YiA site ->
Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->
let top:=Yaa hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->
evaluate(YiA,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(Yag owns hp top) ->Yau site ->
reg fin(Yag owns hp top) /\Yau fin.

Theorem Yj75 start:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n YF<=w2n bs ->w2n YF<=floor ->w2n YF<=w2n arr+128 ->
YgCw ->
forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key /\Yb5 20 owns key) ->
Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns /\Yau call ->reg fin owns /\Yau fin.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init & Links).
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & Fm & Mf & TopFit & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(YdMb call fin hp len _ _ _ value Mc Ptr Max Len(Yabk start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=Yaa hp(n2w 32))in *.
assert(Group:reg site(Yag owns hp top)).
{ refine(YdR5 call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n YF)Mc Init Prefix Ptr H(Ymq _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yau site).
{ refine(YMx call site bs tx msg fence first hp top owns hp 0(w2n YF)
(proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Low High _;exact(Mem a Low High). }
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))
Small Range(proj1 Room)H Exec Cut' Group L)as((Gr & Cat) & Keep).
split.
- refine(YfV last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(Yd4 last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- exact(Yb8 last fin Last Keep).
Qed.
End Hash.
End Qa7t.

Module Q1n.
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
Import QaA QgD Qas QT QDp QCT QU QdI QbC QQ Qab Qdp QJ QaW QAv QY7 QcU Qic QWd QIr Qad Qbo QaT QAy QcC.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YgCE {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbH bs tx log bo arr floor ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yau u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
reg v /\Yau v) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros base reg Map Key Q Base Room(J & Cap)Geo Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s /\Yau s).
refine(Y1w en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R & W);split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 s z E W).
- intros s z Ms Data Dom Byte(R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R & W).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(YyG en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(Yx3 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YaQa u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YVG tab key val value
(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YVG;cbn[List.In];tauto)
ltac:(unfold YVG;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
exact(conj Rt L).
+ exact(Clear u v value At R W Eval ltac:(lia)).
Qed.
End Q1n.

Module Q1b.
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
Import QaA Qf8 QgD Qht Qas QY QT QP5 QdI QbC Qdl QZ QQ QVN Qab QaW Qac QAv Q0U Qub Q1a QcU Q0G Qic QVH Qaq Qaz QaO Qad Qbo QaT QAy QcC.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YeQU {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbH bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros base reg key Map Base Room(J & Cap)Geo Buf End Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qf8.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
set(P:=fun s:state 64 F=>reg s /\Yau s /\Yj s tx 32=Yj en tx 32).
enough(Result:P t)by exact(conj(proj1 Result)(proj1(proj2 Result))).
refine(YbKI en t P ret Map Run _ _ _(conj Init(conj Links eq_refl))).
- intros s z E(R & W & Cell);split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Yb8 s z E W)|change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R & W & Cell).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;exact Cell].
- intros b u v value Kind At Eval(R & W & Cell).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+ destruct(Ycyv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(Yc1A en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjn u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yb8x u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
* split.
{ pose proof(proj1 R)as(hp & o & f & w & H & _).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMx u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+ destruct(YVF en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Ycvt u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt & L & Cells).
split;[exact Rt|split;[exact L|]].
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia|lia].
Qed.
End Q1b.

Module QbdK.
Import Qu5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgD Qas QT QU QdI QbC Qiu Qan Qaj QQ QcQ Qab Qai QaPd Qdp QJ QaW QUl QVf Qa7t QAv QY7 QaKj QcU Qic QaH5 QhK QavA Qaa QIP QG Qad QaT QdZ QcC Qae.
Import QCM Q1n Q1b Qaz.
Import Qm8.
Open Scope N_scope.

Import alignment.
Import QZ QY.

Lemma Yj7V {F}(entry call:state 64 F)msg ptr(watch:word 64->Prop) (owns:word 64->N->Prop):
watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key /\Yb5 20 owns key) ->
YcjX entry msg watch call ptr ->exists key,Ya call(strlit "addr")key /\Yb5 20 owns key.
Proof.
intros WatchMsg(key & AtEntry & OwnedKey)Origin;exists key;split;[|exact OwnedKey].
destruct Origin as(finish & install & last & rv & _ & _ & _ & _ & _ & (m & k0 & AtInstall & Address & Field) & Message & FloorMsg & Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as <-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as <-;exact Address.
Qed.

Theorem Yj7H input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->Ybt entry log ->
YTp root ->Ygo start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
YgCw root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room.
intros call site fin hash ptr len value At(key & Address & OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(wide:=Yag owns hash top).
set(bytes:=w2n stop-w2n packet).
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybr st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(Good:=fun x=>reg x /\Yau x).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(Yb6p site Good tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init Links)).
- intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y E W).
- intros x(((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys(R & W);split.
+ refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(YsY x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot(R & Prev)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y8E hash top hash 32 Al(Ymq _ _) (N.le_refl _)Fit a W). }
pose proof(YlK root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YaQa x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y2W tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y2W;cbn[List.In];tauto)
ltac:(unfold Y2W;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt & L & Cells).
exact(conj Rt L).
- intros body x out v Kind Visit K(R & Prev)Run;pose proof(YaN _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct Kind as[->| ->].
2:{ pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(YlK root entry _ x log(proj1 M)Stable To J)as Names.
refine(YgCE x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room Names Geo _ R Run ltac:(lia)Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(YoV input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(YlK root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(YeQU u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room Ju Geo Buf0 KeyEnd Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as Get.
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygo start(Yh guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
assert(Sub:forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)
by(intros b n B;left;exact(Base _ _ B)).
exact(YaP8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(Y8t _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End QbdK.

Module QX1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 Qh5 QN QG Qaz QdZ.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.

Theorem YGG input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->Ybt en log ->
YTp root ->Ygo start root en ->
reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->
YD4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected root.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names Stable Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
intros x fin hp len v Path(key & region & Address & Tgt & Size & Cover)Code Len Small Range Exec Cut((Rx & Catalog) & Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yp6 x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
pose proof(Yj7H input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Bounds Names Stable Origin Root Room)as Hashed.
destruct(Yj75 root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start M(Qau.Yad _ _ _ D)Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Hashed
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Rt & Ct) & Lt).
exact(conj(conj(Yd4 fin bs tx msg fence first wide protected Sub Rt)Ct)Lt).
Qed.
End QX1.

Module Qaly.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import QnF Qc6.
Import Qgp Qus QdJ QlH Qaq Qa4 QhX QjG Qc4 Qd2 Qar QbM.
Import QmO.
Import QAa QaHa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Let Limit:=fun x:state 64 F=>YeO dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp /\w2n hp<=w2n Yy /\
YpX x dir(w2n tx)parts records zones index /\
(forall b len,(sel b len /\w2n arr+128<=w2n b /\w2n b+len<=w2n tx) ->
forall a,YA b len a ->memory y a=memory x a).

Lemma older_read_keep(x y:state 64 F)hp:
L x ->Limit x ->Yo x hp ->w2n hp<=w2n Yy ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h & parts & records & zones & index & Ptr & Frozen & Span).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top & _ & _ & _ & P & _ & _ & _ & T & Fm & M & End & _).
unfold Yo in P;rewrite H in P;injection P as <-.
intros b len(_ & _ & Stop)a[Lo Hi];apply Words;lia.
Qed.

Definition history_read_sites(s:state 64 F)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->Ydx L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).

Lemma read_keep_same(x y a b:state 64 F):
Yl a=Yl x ->Yl b=Yl y ->Keep a b ->Keep x y.
Proof.
intros E D(hp & parts & records & zones & index & H & Max & (h & Dir & Reads & Name & Ready) & Words).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl x)hp);now rewrite <-E|split;[exact Max|split]].
- exists h;split;[exact(Yty a x h dir parts records zones(eq_sym E)Dir)|].
change(Y2S(Yl x)h dir parts records zones(w2n tx) /\
FLOOKUP(globals(Yl x))(Yae false)=Some(ValWord(Yv index)) /\
Yay(Yl x)h index).
rewrite <-E;auto.
- intros base len Piece addr In.
change(memory(Yl y)addr=memory(Yl x)addr);rewrite <-E,<-D.
exact(Words base len Piece addr In).
Qed.

Definition history_observed_step(s:state 64 F)lower :=
forall x y,QbE.driver_prefix s x ->live_history L s x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.

Theorem history_observed_from_sites(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish & Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R & W);split;[exact(YfV x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeF _ On0)as(w0 & Guard0 & NZ & Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Ycf s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YaOu driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ assert(Origin:Ydx L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcP(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin
(Lf pre mid Frame Old) (Lf(YcP(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (Ym8 dir(w2n arr+128) (w2n tx)sel pre mid Frame Bound))).
+ set(a:=Ybj(Ya2(dec_clock pre))pc)in *.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Origin:Ydx L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(Yjq(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(Yer a op))as[Test|No].
* pose proof La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YEK a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
exact(older_read_keep a out hp La(Ym8 dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
* assert(Edge0:Ywf L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Yjq(dec_clock pre)out pc)out eq_refl Next)
(Ym8 dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)).
Qed.
 
Theorem history_reads_from_sites(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->YaBC L s dir(w2n tx)lower(w2n arr+128)sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)
as(hp & _ & _ & _ & _ & H & Cap & _ & Words).
destruct Bound as(h & ps & rs & zs & ix & Ptr & Frozen & Cover).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.

Theorem history_observed_prefix(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->Limit s ->
forall x,live_history L s x ->Yal Yap x=true ->lower<clock x ->
forall b len,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->
forall p,YA b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YAe L s dir(w2n tx)lower(w2n arr+128)sel M Seed
(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)
as(hp & _ & _ & _ & _ & _ & _ & _ & Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End Qaly.

Module Qamz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import QnF Qc6.
Import Qgp Qus QdJ QlH Qaq Qa4 QhX QjG Qc4 Qd2 Qar QbM.
Import SourceSemantics.
Import HostMemory.
Import Qaly Qbx QdU QdI QQB QaYQ Qa6Z QjJ QG Qih.
Import Qf8 Qht Qah Qba Qawa QGB Qaz Qby Qahp QeY.
Import QmO.
Import QAa QaHa.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Let Limit:=fun x:state 64 F=>YeO dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp /\w2n hp<=w2n Yy /\
YpX x dir(w2n tx)parts records zones index /\
(forall b len,(sel b len /\w2n arr+128<=w2n b /\w2n b+len<=w2n tx) ->
forall a,YA b len a ->memory y a=memory x a).


Lemma band_read_keep(x y:state 64 F):
L x ->Limit x ->w2n arr+128<=floor ->
(forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp & parts & records & zones & index & H & Frozen & Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h & os & fs & ws0 & Ptr & _ & Max & _).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_ & Base & End);apply Words;lia.
Qed.
End Driver.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Let Limit:=fun x:state 64 HostMemory.HostMemory=>YeO dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp /\w2n hp<=w2n Yy /\
YpX x dir(w2n tx)parts records zones index /\
(forall b len,(sel b len /\w2n arr+128<=w2n b /\w2n b+len<=w2n tx) ->
forall a,YA b len a ->memory y a=memory x a).

Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->Ydx L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->YGH(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).


Theorem history_reads_from_writers input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->
Yho start pl ->w2n pl<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl & End & Gap & Arr & Floor) (Fin & Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg & _) & _) & Stack).
destruct Reg as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & LimitHp & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(classic(YjQ op))as[Ar|Ar].
{ destruct(YazI input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_ & _ & _ & _ & W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
destruct(Yauy start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)
as(_ & _ & W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(Yabd a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YJf input ctxt s0 k a D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_ & _ & W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[unfold YRg;lia|lia].
Qed.
End History.
End Qamz.
