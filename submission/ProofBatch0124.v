From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0041 ProofBatch0067 ProofBatch0014 ProofBatch0002 ProofBatch0007 ProofBatch0037 ProofBatch0057 ProofBatch0035 ProofBatch0005 ProofBatch0004 ProofBatch0120 ProofBatch0123 ProofBatch0081 ProofBatch0003 ProofBatch0083 ProofBatch0022 ProofBatch0054 ProofBatch0066 ProofBatch0077 ProofBatch0086 ProofBatch0097 ProofBatch0091 ProofBatch0040 ProofBatch0080 ProofBatch0055 ProofBatch0047 ProofBatch0011 ProofBatch0089 ProofBatch0084 ProofBatch0098 ProofBatch0100 ProofBatch0099 ProofBatch0090 ProofBatch0018 ProofBatch0058 ProofBatch0021 ProofBatch0024 ProofBatch0013 ProofBatch0085 ProofBatch0082 ProofBatch0073 ProofBatch0052 ProofBatch0001 ProofBatch0122 ProofBatch0046 ProofBatch0093 ProofBatch0034 ProofBatch0092 ProofBatch0036 ProofBatch0039 ProofBatch0063 ProofBatch0121 ProofBatch0045 ProofBatch0076 ProofBatch0012 ProofBatch0025 ProofBatch0051 ProofBatch0095 ProofBatch0102 ProofBatch0096 ProofBatch0101 ProofBatch0060 ProofBatch0026 ProofBatch0062 ProofBatch0059 ProofBatch0108 ProofBatch0109 ProofBatch0110 ProofBatch0032 ProofBatch0078 ProofBatch0074 ProofBatch0088 ProofBatch0038 ProofBatch0029 ProofBatch0044 ProofBatch0010 ProofBatch0053 ProofBatch0049 ProofBatch0056 ProofBatch0043 ProofBatch0068 ProofBatch0069 ProofBatch0070 ProofBatch0028 ProofBatch0075 ProofBatch0020 ProofBatch0117 ProofBatch0118 ProofBatch0071 ProofBatch0072 ProofBatch0009 ProofBatch0019 ProofBatch0104 ProofBatch0106 ProofBatch0111 ProofBatch0114 ProofBatch0064 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
Module QcPd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT Qag QU Q3a Q23 Qe0 QbW Qwi QaF Qaa Qao QM9 QM2 Qom QK7 QME Q0W QaU QaY Qbn QQ Qbb Qbd QOI Qaj QYe QcPc QN Qkj Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiGz {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaC s ev rec ->evaluate(YRP,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5L,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAz s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB1 s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdV x u(w2n hp)(w2n nbytes) /\evaluate(YSV,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdB0 x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB2 x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YaC u ev rec).
{ apply(YdzQ s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaZ r)by(destruct r;exact Good||exact Logic.I).
destruct(Y9d u ev rec Fr Gap Lu)as(Cls&_&_&Apart&_).
pose proof(Yf8x YSV u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(YdzR s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold Yl;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n Yy)with scratchStart in Fit.
destruct Fr as(_&HiEv&_);change(w2n ev+280<=2965299200)in HiEv.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiH0 {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaC s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVh s nbytes Arg)in Run.
destruct(Y9d s ev rec Fr Gap(conj Stack(conj Bank Packet)))as(Cls&_&_&Apart&_).
change(evaluate(Seq(push_charge nbytes)YRP,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(Y1t(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+exact(Yf8x _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Good).
- pose proof(Y1t(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(Yf8x _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yig s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(YiGz u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem YiH1 {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaC s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(Ybto b Range)as L.
unfold routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlE _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Ybtr b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YbuA b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(YiH0 en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(YeB u t ev rec End Next)|unfold Yl;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.
Theorem YiH2 {F}(s t:state 64 F)ev rec hp b:95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(YiGt s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiH1 b(YaY s(n2w b))z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End QcPd.
Module QcPe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QZ Ql9 QaF QaG Qfs QQ Qbz Qbd Qb5 QJ QN QG Qkj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbW Qwi Qao FrameIterationWork Qab Qff QeU.
Import QYe QcPd QcPc QN4 Qad Qbaw Q8V Qe0.
Local Opaque Yxy YcP.
Theorem YiH3 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8)hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Yfd a op ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->YaC a ev rec ->FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(Yz,a)=(None,out) ->YdO a out ev rec/\Yl out ev 112=Yl a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS a ev rec Sx)as Low.
assert(B:Yq0(w2n op)=true ->YdO a out ev rec)by(intro Test;exact(Ye1v a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(YhyM a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(YiH2 a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(YiGy a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(YhyN input ctxt s0 k a out root stack ev rec tail op D Site(or_introl LoadOp)Fetch M N Sx Call).
- exact(YhyN input ctxt s0 k a out root stack ev rec tail op D Site(or_intror Jump)Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(YiGx ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(YgVC a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other&Active&Test)].
+exact(YfeR a out ev rec op E Fetch M Fe Gap Sx Call).
+unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2L a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End QcPe.
Module QcPf.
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
Import Qcw Qd6 Qat QgL QaQ QVT Qbi Qau Qae.
Open Scope N_scope.
Lemma YiH4(owns:word 64->N->Prop)key:aligned 3 key ->Yca 20 owns key ->forall j,j=0 \/j=8 \/j=16 ->exists b n,owns b n/\w2n b<=w2n key+j/\w2n key+j+8<=w2n b+n.
Proof.
intros Al(Size&Cover)j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _(ex_intro _ j(conj Small eq_refl)))as(b&n&O&Fit).
unfold YC in Fit;rewrite(YoB key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.
  Lemma Y6d {F}(s:state 64 F)bs tx msg fence first owns key:Y7 s bs tx msg fence first owns ->aligned 3 key ->w2n msg+176<=w2n key ->Yca 20 owns key ->Ycj s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(YiH4 owns key Al Cover 0(or_introl eq_refl))as(b0&n0&O0&L0&H0).
destruct(YiH4 owns key Al Cover 8(or_intror(or_introl eq_refl)))as(b1&n1&O1&L1&H1).
destruct(YiH4 owns key Al Cover 16(or_intror(or_intror eq_refl)))as(b2&n2&O2&L2&H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key/\len=24);split;[|right;auto].
apply(Yf0n s bs tx msg fence first owns(fun b len=>b=key/\len=24)R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k(-> & ->)Seg.
destruct(proj1 G r I)as((Base&_&Wide&Contents) &Away).
pose proof(YcI s hp _ _ _ _ Contents Base Wide c k Seg)as(_&Size&_).
pose proof(Away b0 n0 c k O0 Seg)as A0.
pose proof(Away b1 n1 c k O1 Seg)as A1.
pose proof(Away b2 n2 c k O2 Seg)as A2.
clear -A0 A1 A2 L0 L1 L2 H0 H1 H2 Size;unfold YU in*;lia.
- intros b len(-> & ->).
destruct R as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds b0 n0 O0)as(B&_).
pose proof(Bounds b2 n2 O2)as(_&_&T).
split;[lia|split;[reflexivity|intros hp P]].
unfold Yn in H,P;rewrite H in P;injection P as<-;lia.
Qed.
End QcPf.
Module Qja.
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
Import QcPf Qki Qd6 QaQ Qm2 QZ Qao Qaa.
Open Scope N_scope.
Definition YjB {F}(head:state 64 F)msg owns:=forall key,Yl head msg 32=panSem.Word key ->Yca 20 owns key.
  Definition YiH5 {F}(head x:state 64 F)bs msg ev:=exists pm key,Yl x ev 112=panSem.Word pm/\Yl x pm 32=panSem.Word key/\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\ (YcG bs key \/Yl head msg 32=panSem.Word key/\aligned 3 key/\w2n msg+176<=w2n key).
Lemma Yu3 {F}(head x:state 64 F)bs tx msg fence first ev owns:YjB head msg owns ->Y7 x bs tx msg fence first owns ->YiH5 head x bs msg ev ->YjA bs tx msg fence first x ev.
Proof.
intros Root R(pm&key&Link&Field&Place&Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At&Al&Low)];[now left|right].
exact(Y6d x bs tx msg fence first owns key R Al Low(Root key At)).
Qed.
Lemma YiH6 {F}(head x:state 64 F)bs msg ev pm parent:YH parent ->Yl x ev 112=panSem.Word pm ->Yl x pm 32=panSem.Word(parent+n2w 240)%w ->w2n ev+280<=w2n(pm+n2w 32)%w ->YiH5 head x bs msg ev.
Proof.
intros(Low&High&_)Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240/\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End Qja.
Module QcPg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qbbo QZ Qgz Qhw Qaa Qbz Qjw Qki Qja Qio Qsf.
Open Scope N_scope.
Local Opaque evaluate.
Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
  Definition YiH7(s:S) (frames:list(word 64*word 64)) :=forall prefix p r rest,frames=List.app prefix((p,r)::rest) ->YiH5 head s bs msg p \/YtU s p r rest.
Lemma YiH8 s p r rest:YiH7 s((p,r)::rest) <-> (YiH5 head s bs msg p \/YtU s p r rest) /\YiH7 s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All((p,r)::pre));cbn;now rewrite<-E.
- intros(H&T) [|a pre]q u xs E;cbn in E.
+injection E as<- <- <-;exact H.
+injection E as _ E;exact(T pre q u xs E).
Qed.
Lemma YiH9(s t:S)ev rec tail root stack tx fence first:nested_frames root stack((ev,rec)::tail) ->Yei s t ev rec ->Yl t ev 112=Yl s ev 112 ->Yl t msg 32=Yl s msg 32 -> (forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0h bs tx msg fence first s p r) ->YiH7 s((ev,rec)::tail) ->YiH7 t((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(YqG _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->forall i,List.In i Yayi ->Yl t u i=Yl s u i)by(intros q u I i W;exact(Obs _(Links(q,u)I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(YgX4 _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in A;rewrite Yo in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u[Eq|I];[injection Eq as<- <-;lia|].
pose proof(proj1(Ymd _ _ _ _ _ N q u I)).
pose proof(YgX4 _ _ _ N q u(or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:Yl t p 112=Yl s p 112).
{ destruct I as[Eq|J];[injection Eq as<- <-;exact Active|].
destruct(Ymd _ _ _ _ _ N p r J)as(B&_&Roof&_).
pose proof(YgX4 _ _ _ N p r(or_intror J)).
change scratchEnd with 2965299200 in Roof.
apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old pre p r rest E)as[(pm&k&A&B&Place&Src)|[(Tag&Ptr)|(q&u&m&pm&J&Tag&Slot&Ptr&Gap&Same)]].
- left;exists pm,k;rewrite Field;refine(conj A(conj _(conj Place Src))).
destruct Place as[->|G];[now rewrite Root|].
unfold Yl;rewrite High by lia;exact B.
- right;left;rewrite Field, (Keep p r I)by(cbn;tauto).
rewrite(Keep p r I 40)by(cbn;tauto);auto.
- assert(J0:List.In(q,u)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now right).
destruct(Keys q u J0 Tag m Slot)as(k&_&Bound&_).
pose proof(Above q u J0).
right;right;exists q,u,m,pm.
rewrite Field, (Keep q u J0 16), (Keep q u J0 40)by(cbn;tauto).
refine(conj J(conj Tag(conj Slot(conj Ptr(conj Gap _))))).
unfold Yl;rewrite !High by lia;exact Same.
Qed.
Lemma YiHA(s:S)ev rec tail child top cm pm:YiH7 s((ev,rec)::tail) ->Yl s child 112=panSem.Word cm ->Yl s ev 112=panSem.Word pm ->Yl s cm 32=Yl s pm 32 ->w2n child+280<=w2n(cm+n2w 32)%w ->YiH7 s((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply YiH8;split;[|exact Frames].
destruct(proj1(proj1(YiH8 s ev rec tail)Frames))as[(p&k&A&B&_&Src)|[(Tag&Ptr)|(q&r&m&p&I&Tag&Slot&Ptr&_&Same)]].
- rewrite Parent in A;injection A as<-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as<-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End QcPg.
Module QjB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgz QbN QaG Qbz Qjw Qki QcPg Qja Qb1 Qa3.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
Definition Ypx(s:S):=forall ev rec tail,YaH s ev rec tail ->YiH7 head bs msg s((ev,rec)::tail).
Lemma YiHB:Yoe head -> (forall ev,YF head ev ->Yl head ev 112=panSem.Word msg) -> (exists key,Yl head msg 32=panSem.Word key/\aligned 3 key=true/\w2n msg+176<=w2n key) ->Ypx head.
Proof.
intros(e&r&E&R&Tag)Pointer(key&Cell&A&Floor)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(Ymx _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply YiH8;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros[|i pre]p q rest Bad;discriminate Bad.
Qed.
Lemma Yu4(s:S)ev rec tail:Ypx s ->YaH s ev rec tail ->~YtU s ev rec tail ->YiH5 head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(YiH8 head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.
Lemma YiHC(s:S)ev rec tail:YaH s ev rec tail ->YiH7 head bs msg s((ev,rec)::tail) ->Ypx s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma YiHD(s t:S)ev rec tail root stack tx fence first:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yei s t ev rec ->Yl t ev 112=Yl s ev 112 ->Yl t msg 32=Yl s msg 32 ->YoA bs tx msg fence first s ->Ypx s ->YiH7 head bs msg t((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(YiH9 head bs msg s t ev rec tail root stack tx fence first N O A M(Keys ev rec tail C)(Old ev rec tail C)).
Qed.
Lemma YiHE(s t:S)child top ev rec tail root stack tx fence first:YaH s child top((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YaH t ev rec tail ->Yei s t ev rec ->Yl t ev 112=Yl s ev 112 ->Yl t msg 32=Yl s msg 32 ->YoA bs tx msg fence first s ->Ypx s ->Ypx t.
Proof.
intros C N Ct O A M Keys Old.
apply(YiHC t ev rec tail Ct).
exact(YiH9 head bs msg s t ev rec tail root stack tx fence first N O A M(fun p r I=>Keys child top _ C p r(or_intror I)) (proj2(proj1(YiH8 head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End QjB.
Module QcPh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qvy Qbdm QCT QXM Qbfr Qy3 QbdT QcI QZ Qgz Qhw QbN QaG Qbz QJ Qjw QcPg QjB Qa3 Qio.
Open Scope N_scope.
Local Opaque evaluate.
Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(Ypx head bs msg).
Local Abbreviation Keys:=(YoA bs tx msg fence first).
Lemma YiHF(start s t:S)child top parent prev tail:YbZ start s ->YaH s child top((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yei s t parent prev ->Yl t parent 112=Yl s parent 112 ->Yl t msg 32=Yl s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
intros Act Cur Obs Ptr Cell Old Targets.
refine(YiHE head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(Yqt s t parent prev _ _ More(proj1(YqG _ _ _ _ _ Sub))Obs).
Qed.
Lemma YiHG(start s t:S):YbZ start s -> (forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yei s t ev rec/\Yl t ev 112=Yl s ev 112) ->Yl t msg 32=Yl s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&rec&tail&root&stack& ((Act&Cur&_) &_) &Nest&Ch&_)Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A&C&Obs&Ptr).
apply(YiHC head bs msg t ev rec tail).
- exact(conj A(conj C(Yqt s t ev rec _ _ Ch(proj1(YqG _ _ _ _ _ Nest))Obs))).
- exact(YiHD head bs msg s t ev rec tail root stack tx fence first(conj Act(conj Cur Ch))Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
End QcPh.
Module QcPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcI QZ Qe0 QbW QaF Qaa Qcp FrameIterationWork Qa4 QbT QaG Qcm Qbq QaR QQ QaH Qbz Qb6 Qac Qaz Qb5 QlQ QJ Qab Qaj Qjw QcPe QjB QcPh QY QaQ QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qam Qkr QlF.
Definition YiHH {F}(x y u:state 64 F)j pc:= ~YbH(dec_clock x)y j/\ eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ y=Yku(dec_clock x)u pc.
Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Ypx head bs msg).
Definition YiHI:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->T x ->T y/\Yl y msg 32=Yl x msg 32.
Definition YiHJ:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->T x -> (YbH(dec_clock x)y j \/ (exists pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YiHH x y u j pc/\reached driver head Yz a/\ reached QG.entry_call start Yz a/\ eval a Yaq=Some(ValWord(w2w op)) /\ ~Yfd a op/\ evaluate(Yz,a)=(None,u) /\ Yj y=Yj u)) ->T y/\Yl y msg 32=Yl x msg 32.
End Driver.
Theorem YiHK input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiHJ start head cut bs tx msg fence first Live ->YiHI start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YlZ _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&byte&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _(Ycl head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(Ykn _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
set(a:=Ybj(YaX(dec_clock x))pc)in*.
destruct(classic(Yfd a byte))as[Test|No].
2:{ assert(Path:YiHH x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(YbMt(dec_clock x)y(proj1 Mi)Run)as[(mid&fin&Sel&Done&Fm&FinRun& ->)|(q&v&Q&E&Y)].
- exfalso;apply NC.
destruct(YaB YE Ybo mid)as(j' &J').
apply(YCr(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as<-;fold a in E;rewrite Call in E;injection E as<-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns&hp&old&fresh&warm&H&Al&Hi&_&_&_&Msg&Bound&_).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl LiveX)as Entry.
destruct(YiH3 input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)as((EndStack&Obs) &Ptr).
destruct(YGV a u ev rec hp byte Test Fetch Mi Fr(YcS a ev rec Entry)Gap(proj1 Entry)H Hi Call)as(_&_&Keep).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yl;rewrite Mem;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
refine(YiHG head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(YeB u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yl;rewrite Mem;exact Ptr.
- unfold Yl;rewrite Mem;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcPi.
Module QcPj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q0J QbFZ QbFY QbEB QL8 Qzq Q9c Q94 QZ Qag QdZ Ql9 Qe0 QbW QaF Qaa Qao QlC Qayy Qzm Qfs QQ Qbd Qac QJ QcKK QYe QaQ QN QG Qkj Qay Qby Qgr QU3 QbEC.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Import ListNotations.
Import HostMemory.
Lemma YiHL {F}(s:state 64 F)ev rec a:YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->w2n a+8<=scratchStart ->YmS ev rec a/\Ye9 ev rec a/\cellP s ev rec a(memory s a).
Proof.
intros Fr Gap L Small.
pose proof(YcS s ev rec L)as Low.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(A:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Small|intros i I;apply A;cbn in I;lia]|split].
- split;[intros i I;apply A;cbn in I;lia|].
intro E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact L|split;[|reflexivity]].
intros bank c B C;destruct(proj2(proj2(proj2(proj1 L))))as(base&h&cap&fp&top&B' &_&_&_&_&Fit&_).
rewrite B in B';injection B' as<-;left;lia.
Qed.
Lemma YiHM input ctxt s0 k s t ev rec(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(w2w op)) ->Yi13 op ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Y7 s bs tx msg fence first owns ->w2n(YD bs)+64<=w2n tx ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yl t ev 112=Yl s ev 112/\Yl t msg 32=Yl s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&Bs&_)End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(YcS s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y9d s ev rec Fr Gap Live)as(Class&Hand&Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply Yo;pose proof(w2n_lt hp);lia).
destruct(YiHL s ev rec key Fr Gap Live ltac:(lia))as(Ck&Hk&Lk).
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(Y76 input ctxt s0 k s D Site)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
destruct Ar as[A|A].
+assert(C:YfHg(w2w op)=true/\Y2l(w2w op)=true).
{ change(YfHg(n2w(w2n op))=true/\Y2l(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YU9 input ctxt s0 k s t ev rec _ D Site(proj2 C)Fetch M Fr Gap Live Call)|split].
*exact(YfSN input ctxt s0 k s t ev rec addr ws _ D Site(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfSN input ctxt s0 k s t ev rec key ws _ D Site(proj1 C)Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
+destruct(YfZZ _ A)as(C&Pr).
split;[exact(YU9 input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
*exact(YfZQ input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfZQ input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
- rewrite B64 in Fetch.
split;[exact(YU9 input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call)|split].
+exact(YfLf start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfLf start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia)ltac:(right;lia)Lk Call).
- rewrite B92 in Fetch.
split;[exact(YfSV input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+exact(YfSZ input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+destruct(YLN input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk2 input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0084.QbEC.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y9f input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
apply(W key);[unfold YU0;lia|lia].
Qed.
End QcPj.
Module QcPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcI QZ QbW QaF Qcp FrameIterationWork Qa4 QbT QaG Qbq QaR QQ QaH Qbz Qaz Qb5 QJ Qab Qaj Qjw QjB QcPh QaQ QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcPi QcPj QcKK Qao Qah Qb3 Qay.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Ypx head bs msg).
Definition YiHN(other:S->word 8->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->T x -> (YbH(dec_clock x)y j \/ (exists pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YiHH x y u j pc/\reached driver head Yz a/\ reached QG.entry_call start Yz a/\ eval a Yaq=Some(ValWord(w2w op)) /\ other a op/\ evaluate(Yz,a)=(None,u) /\ Yj y=Yj u)) ->T y/\Yl y msg 32=Yl x msg 32.
End Driver.
Definition YiHO {F}(a:state 64 F)(op:word 8):= ~Yfd a op/\ ~Yi13 op.
Theorem YiHP input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n tx -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiHN start head cut bs tx msg fence first Live YiHO ->YiHI start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YiHK input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybj(YaX(dec_clock x))pc)in*.
destruct(classic(Yi13 byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl LiveX)as Entry.
destruct(YiHM input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry(Ya4 x a bs tx msg fence first eq_refl owns Rt)Bound Call)as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yl;rewrite Mem;exact Msg].
refine(YiHG head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(YeB u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yl;rewrite Mem;exact Ptr.
- unfold Yl;rewrite Mem;exact Msg.
Qed.
End QcPk.
Module QcPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgz Qhw QbN Qkg QpO Qbz Qjw QcPg Qja QjB Qa3 Qio.
Open Scope N_scope.
Local Opaque evaluate.
Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
  Definition child_address(t:S)ev child fresh:= (Yl t fresh 16=panSem.Word(n2w 2) /\Yl t child 112=Yl t fresh 40) \/exists cm,Yl t child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\ (Yl t cm 32=panSem.Word(ev+n2w 240)%w \/exists pm,Yl t ev 112=panSem.Word pm/\Yl t cm 32=Yl t pm 32).
Lemma YiHQ(start a u:S)lower ev rec tail root stack:YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YWP start a a u ev rec tail lower ->Yl u ev 112=Yl a ev 112 ->Yl u msg 32=Yl a msg 32 -> (forall child fresh,YaH u child fresh((ev,rec)::tail) ->child_address u ev child fresh) ->YoA bs tx msg fence first a ->Ypx head bs msg a ->Ypx head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(YqG _ _ _ _ _ N))as Links.
assert(More:Yei a u ev rec ->YiH7 head bs msg u((ev,rec)::tail)).
{ intro Obs;exact(YiHD head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out&Obs) &_)|(Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_)].
- pose proof(proj1 Out)as(E&R&_).
apply(YiHC head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(Yqt a u ev rec _ _(proj2(proj2 C))Links Obs))).
- pose proof(Yqt a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaH u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(YiHC head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm&Site&Gap& [Mask|(pm&Parent&Copy)])].
+apply YiH8;split;[right;now left|exact(More Obs)].
+apply YiH8;split;[left|exact(More Obs)].
exact(YiH6 head u bs msg child cm ev(proj1(proj1(YaL _ _ _ N)))Site Mask Gap).
+exact(YiHA head bs msg u ev rec tail child fresh cm pm(More Obs)Site Parent Copy Gap).
Qed.
End Published.
End QcPl.
Module QcPm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgz Qhw QbN Qkg QpO Qbz Qjw QcPg QjB Qa3 Qio.
Open Scope N_scope.
Local Opaque evaluate.
Import QbON Qbbo QU Qki Qaa QJ QcNR QaG QcPl.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiHR {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/exists pm,Yl a ev 112=panSem.Word pm/\Yl a pm 32=panSem.Word recipient).
Import QaQ Qad Qao.
Lemma YiHS(head:S)bs tx msg fence first ev: (exists owns,Y7 head bs tx msg fence first owns) ->Qao.YH ev ->YfyV ev(msg+n2w 32)%w.
Proof.
intros(owns&hp&old&fresh&warm&_&_&Max&_&_&_&Size&Room&_) (Floor&Limit&_).
change(w2n Yy)with 2952790016 in Max.
change(scratchStart)with 2952790016 in Floor.
change(scratchEnd)with 2965299200 in Limit.
assert(Off:forall p:word 64,w2n p<=2965299200 ->forall i,i<=32 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p Hi i Le;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- left;rewrite Off by lia;lia.
Qed.
Lemma YiHT(head a u:S)bs tx msg fence first ev rec tail root stack child fresh op:YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yei a u ev rec ->Yl u ev 112=Yl a ev 112 ->Yl u msg 32=Yl a msg 32 ->YoA bs tx msg fence first a ->Ypx head bs msg a ->YF u child ->YiB4 a u op ->(exists owns,Y7 a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active(en&mid&ch&cm&At&Run&Exit&Act&Link&Above&Args&Supply) (owns&Rt).
unfold YF in Act;rewrite Active in Act;injection Act as<-.
assert(Bound:forall pm,Yl a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(YiH8 head bs msg a ev rec tail)(Targets ev rec tail C)))as[(q&key&Eq&_&Place&_)|Saved].
- rewrite Parent in Eq;injection Eq as<-;exact Place.
- destruct(YuP a bs tx msg fence first ev rec tail C Old Saved)as(q&key&Eq&_&_&Place).
rewrite Parent in Eq;injection Eq as<-;exact Place. }
assert(Keep:forall z:S,Yei a z ev rec ->forall pm,Yl a ev 112=panSem.Word pm -> (Yl a ev 112=panSem.Word msg ->Yl z msg 32=Yl a msg 32) ->Yl z pm 32=Yl a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(YgX4 _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in High;rewrite Yo in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YiHS a bs tx msg fence first ev(ex_intro _ owns Rt) (proj1(proj1(YaL _ _ _ N))))as Safe.
destruct(Supply ev rec(proj1 C)(proj1(proj2 C)))as(Watch&ParentSlot&Quiet&Paid).
assert(Actual:YiHR a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm&Parent&Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(YaL _ _ _ N)))as(_&Limit&_).
change(w2n ev+280<=2965299200)in Limit.
rewrite Eq in High;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Quiet Q)as(Preserved&pm&Parent&sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right].
exists pm;split;[exact Parent|].
rewrite<-(Keep en Watch pm Parent(fun _=>eq_trans(eq_sym(Preserved bs tx msg fence first owns Rt))Root));exact Inherited. }
destruct Actual as(sender&recipient&Caller&To&Kind).
pose proof(proj2(Args sender recipient Caller To))as Field.
right;exists cm;refine(conj Link(conj Above _)).
destruct Kind as[->|(pm&Parent&Same)];[now left|right].
exists pm;split;[exact(eq_trans Ptr Parent)|].
symmetry;rewrite Field,<-Same.
exact(Keep u Obs pm Parent(fun _=>Root)).
Qed.
  Lemma YiHU(head start a u:S)bs tx msg fence first lower ev rec tail root stack op:YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YWP start a a u ev rec tail lower/\YiB5 a u op ->Yl u ev 112=Yl a ev 112 ->Yl u msg 32=Yl a msg 32 -> (exists owns,Y7 a bs tx msg fence first owns) ->YoA bs tx msg fence first a ->Ypx head bs msg a ->Ypx head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(YiHQ head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New&_)];auto.
- intros child fresh Next.
destruct Cases as[((Ex&Obs) &_)|(New&Kind)].
+destruct Next as(A&B&Ch).
destruct(proj1 Ex)as(Act&Cur&_).
unfold YF in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(Yqt a u ev rec _ _(proj2(proj2 C)) (proj1(YqG _ _ _ _ _ N))Obs)as Old.
pose proof(Ymx _ _ _ _ Old _ Ch)as E.
apply(f_equal(@List.length _))in E;cbn in E;lia.
+specialize(Kind fresh(proj1(proj2 Next))).
destruct(classic(Yl u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(YiHT head a u bs tx msg fence first ev rec tail root stack child fresh op C N(proj1 New)Ptr Root Keys Targets(proj1 Next) (proj2(proj2 Kind)NC)Address). }
destruct(proj1 Kind Tag)as(_&ch&cr&m&key&Act&Cur&_&Link&Slot&_).
destruct Next as(A&B&_);unfold YF in Act.
rewrite A in Act;injection Act as<-.
rewrite B in Cur;injection Cur as<-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End QcPm.
Module QcPn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgx QZ Ql8 Qaw Ql9 Qe0 QbW Qan QaF Qaa Qao QbE Qns QmA QQ Qnu Qmh QdM QhK Qac QJ QcKL QYe QaQ QN QG QkE Qmp Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHV input ctxt s0 k a u v ev rec bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->YZ a ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a bs tx msg fence first owns ->w2n YG<=w2n bs ->YdO a u ev rec/\Yl u ev 112=Yl a ev 112/\Yl u msg 32=Yl a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_)S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YcS a ev rec L)as Lo.
pose proof(YUk start a M(Yac guestAst _ s0 D)Site)as ReadyK.
split;[exact(proj1(Yi17 input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(YgE3 input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)as(_&_&Keep).
apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Y9d a ev rec Fr Gap L)as(C&H&P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in*.
assert(O:w2n x=w2n ev+112)by(unfold x;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(YfWV input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(Yvx a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(YfOB input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfOB input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfNt input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+exact(YfU0 input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(YfM0 a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(YfNV input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold YmA;cbn[YSM List.In]in I;lia.
- destruct(Ye2V a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfN7 a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+exact(YfMx a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcPn.
Module QcPo.
Import QcPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgx Qb3 QZ Qaw Ql9 QbW Qan QaF FrameIterationWork Qa4 Qao QbT QaG QbE Qah Qcm QQ QaH Qbz Qai Qci QJ Qab Qaj QcPk QcPn QjB QcPh QY QaQ QN QG Qay Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiHW input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop) (before after:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YB QG.entry_call start cut ->YA QG.entry_call start cut -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) -> (forall x a u ev rec op owns,Live x ->Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->before a op ->~after a op ->evaluate(Yz,a)=(None,u) ->YZ a ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a bs tx msg fence first owns ->YdO a u ev rec/\Yl u ev 112=Yl a ev 112/\Yl u msg 32=Yl a msg 32) ->YiHN start head cut bs tx msg fence first Live after ->YiHN start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybj(YaX(dec_clock x))pc)in*.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_&_&_&Buf&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl LiveX)as Entry.
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:YZ a)by exact(Ymi start x Yb9 cut M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap(Ya4 x a bs tx msg fence first eq_refl owns Rt))as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yl;rewrite Mem;exact Msg].
refine(YiHG head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(YeB u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yl;rewrite Mem;exact Ptr.
- unfold Yl;rewrite Mem;exact Msg.
Qed.
Definition YiHX {F}(a:state 64 F)(op:word 8):=YiHO a op/\ ~Ynd a(w2n op).
Theorem YiHY input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YB QG.entry_call start cut ->YA QG.entry_call start cut ->w2n(YD bs)+64<=w2n tx ->w2n YG<=w2n bs -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiHN start head cut bs tx msg fence first Live YiHX ->YiHI start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(YiHP input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(YiHW input ctxt s0 k head cut bs tx msg fence first Live YiHO YiHX D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YiHV input ctxt s0 k a u(w2n op)ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End QcPo.
Module QcPp.
Import QcPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QeO Qgw Qan FrameIterationWork QbT QaG QaH Qai QJ QmB Qpr QcPk QcPo QaQ QN QG Qay QkE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiHZ {F}(a:state 64 F)(op:word 8):=YiHO a op/\ List.In(w2n op)YfS.
Lemma YiHa {F}(a:state 64 F)(op:word 8):YiHX a op -> (List.In(w2n op)YgB4 ->Yer a/\forall ev,YF a ev ->YMh(memory a)ev=true) ->YiHZ a op.
Proof.
intros(Prev&No)Ranges;split;[exact Prev|].
destruct Prev as(P&Other).
assert(N:~Yk4 op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
destruct(YgBG a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgB4 in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.
Theorem YiHb input ctxt s0 k head lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->w2n(YD bs)+64<=w2n tx ->w2n YG<=w2n bs -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YkP head lower Live ->YiHN start head(lower+1)bs tx msg fence first(payment_history Live head)YiHZ ->YiHI start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(YiHY input ctxt s0 k head(lower+1)bs tx msg fence first(payment_history Live head)D At U P Bound Low(fun x H=>Heap x(proj1 H))_).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybj(YaX(dec_clock x))pc)in*.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _(conj Call End))))).
apply(YiHa a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YHu start a x(evaluate_decls_functions _ guestAst s0 D)Site eq_refl(Meter x Past On ltac:(lia) (proj2 Lx)a byte eq_refl Here Fetch(or_introl Range))).
Qed.
End QcPp.
Module QcPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSC Qrt QgK BBCopy QcI QZ QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QbE QaJ QSx Qcm Qbq QaR QaH Qkr Qai Qaz QJ QdY QcPE QN QCW QG Qap Qm9 QfE Qla Qrh Qqi Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->Yrp start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=244 \/w2n op=250) ->forall ev rec,YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Core)head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(Yi70 _ _(Yi8M _ _(YiBY _ _(YiBa _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YX5 x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(YiFm input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
Qed.
End QcPq.
Module QcPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgK BBCopy Qab QcI QZ QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QbE Qah Qbq QaR QQ QbM QaH Qkr Qac Qai Qaz QJ QY QN QCW QG Qap Qar.
Import QcOM QcOO QhZ QzS Q9G QcOS QcOT QcOW Qkg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHd input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YA5 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiDd input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(YiDg input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
intros(_&h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yl e ev 112=Yl a ev 112)by(unfold Yl;now rewrite Mem).
rewrite Ptr.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiB1 a u anchor ->Ywv w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiB0 anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Start:YiDa true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDn true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDq true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(YiDu true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End QcPr.
Module QcPs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QgR QZ QT Qh2 QCP Qe0 QbW Qan QaF Qaa Qao QaG QbE Qah Qzy Qzm Qte QcK4 QQ QbM Qac QJ QRh QRY QY QN QG Qay Qby QcK3 Qab Qpy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiHe input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->YxY lower s ev rec -> (forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yi00 s h ev rec lower watch) ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Low Below Memory Extra.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
pose proof(Yi0B input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
destruct(YWE s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(Yhz6 Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:Yhzv s ev rec watch h).
{ split;[exact(YhJ s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Yk2 input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(Yw5 s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
destruct(Yi01 s h z ev rec kb bs lower r watch(or_intror Below)ltac:(lia)ltac:(lia) (Extra h At E)Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)Live Body Flow ltac:(lia))as(((Stack&Obs) &Bz) &Slot).
exact(YZm z ev rec _ _ Below Stack Slot).
Qed.
Theorem YiHf input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->YxY lower s ev rec ->Yi0D lower s ev rec msg ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Sponge Memory Cells.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(Yi0E input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp&_&_&_&_&_&_&_&_&_&Size&First&_).
refine(YiHe input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(YcS s ev rec St)|].
exact(conj Gap(conj(proj1 St)L)).
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QdH QcJw QeC Qma Qat.
Theorem YiHg input ctxt s0 k(s t:S)ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YxY lower s ev rec ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeO s p base len ->forall watch,YC base len watch ->Yi0C lower s ev rec watch ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L(X&Rt&All)Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own&Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(YiHe input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory(Yi0F input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(YcS s ev rec St)|exact(conj Gap(conj(proj1 St)L))].
- unfold YC in Cell;lia.
- destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YC in Cell;lia.
Qed.
End QcPs.
Module QpV.
Import Qji QcKC Qlq QcKR QcL0 QeC QcL3 Q6J Qha Qco QcLG QcOo QcP8 QcPA QcPG QRh QcPJ QcPI QcPF QcPE Qla Qrt QRY QcPM QcL2 Qb3 Qac QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qd0 QgK Qei BBCopy QcI QZ QcPN Qaw QbW QaF FrameIterationWork Qa4 Q5T QbT QbN QaG Qah Qcm Qkg Qbq QaR QQ QaH Qbz QhM Qai Qci Qaz Qaf Qaq QJ Qab QcPW QmB Qjw QcKG QoZ Qpr Qqc QdY Qqw Qki QcPk QcPg QcPi Qja QjB QcPh QcPm QcPp QY QN QG Qap Qqy Qar.
Import QcPq QcP7 QgU QcPr QhZ QRh QcPM Qdv QaK QaE Qan QcKx QcKh QdA QcKf QcK9 QcPs Qpy QcKO QcNd QcNU QgR Qiv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiHh(head x y:S)bs msg:Yj y=Yj x ->Ypx head bs msg x ->Ypx head bs msg y.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(YhF y x _ _ _(eq_sym Mem)Ch)as Sp.
specialize(Keep ev rec tail(conj A(conj B Sp))).
unfold YiH7,YiH5,YtU,Yl;now rewrite Mem.
Qed.
Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiHi rp rs rn ro ra rl rg:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->Ypx head bs msg x -> (forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YiHH x y u j pc ->reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->YiHZ a op ->evaluate(Yz,a)=(None,u) ->forall ev rec tail,YaH x ev rec tail -> (w2n op=85 ->Yi2w a bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail)) /\ (Ycx a bs tx msg fence first((ev,rec)::tail) ->Yi0R a msg((ev,rec)::tail)))).
End Duties.
Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yam a bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ YmQ bs pl rows n bo arr tx log builder msg fence first a/\ YlQ a/\Yaw a/\YbF a log.
Theorem YiHj input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->Yna start(cut+1) ->Yrp start(cut+1) ->YCf start(cut+1) ->YA5 start(cut+1) ->YiC1 start(cut+1) ->payment_rejected start(cut+1) ->YkP head cut Live -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut+1<=clock x ->Live x ->forall a,Yj a=Yj x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\YjB head msg owns) ->YiHi start head(cut+1)bs tx msg fence first(payment_history Live head)rp rs rn ro ra rl rg ->Yi1S start head(cut+1)bs rp rs rn ro ra tx rl rg msg fence first(fun x=>payment_history Live head x/\YoA bs tx msg fence first x/\Ypx head bs msg x) ->Yi3O start head(cut+1)bs tx msg fence first Live(fun x=>YoA bs tx msg fence first x/\Ypx head bs msg x) ->YiHN start head(cut+1)bs tx msg fence first(payment_history(packet_live Live start bs tx msg fence first)head)YiHZ.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps x y j Past On Run Next((Hx&Full&Stack&Own&Order) &Hpx) ((Hy&_) &Hpy)Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(Yi3L Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(Yi3L Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc&u&b&Path&Here&Site&Fetch&WriterTest&Body&Frame)].
{ destruct(YiG7 input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)as(child&rec&parent&prev&rest&Chain&Active&Cur&Obs&Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))].
exact(YiHF head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur Obs Ptr(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))Keys Targets). }
set(a:=Ybj(YaX(dec_clock x))pc)in*.
pose proof Path as(NC&Pc&End).
pose proof WriterTest as((No&_) &Writer).
pose proof(YCE(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yyv _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yer(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:YZ a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Ymi start x Yb9 lower M(Yac _ _ _ D)U P eq_refl(reached_trans _ _ _ _ _ _ At(Ycl head x Past))ltac:(lia)). }
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaH x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec(or_introl eq_refl))as Packet.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in*;lia).
destruct(RootAt x Past On TimeX(proj1 Lx)a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x(proj1 Lx))as(owns&RuntimeAtX&RootQuery).
assert(Watch:YPU a(w2n b) ->qbb a ev rec u/\(~List.In(w2n b)Yn5 ->Yl u ev 112=Yl a ev 112)).
{ intro Light;exact(YiGo input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:YPU a(w2n b) \/(~YPU a(w2n b) /\List.In(w2n b)Yo9)).
{ destruct(classic(YPU a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)Yo9))as[I|Not];[exact I|].
destruct(YiGe a _ Writer Heavy Not)as(Range&Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(YHu start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror Range)))). }
assert(Fields:Yl u ev 112=Yl x ev 112/\Yl u msg 32=Yl x msg 32).
{ destruct(classic(List.In(w2n b)Yn5))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
assert(Fa:eval a Yaq=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(YiG6 input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer&Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec(w2n b)60)as[CopyOp|OtherCopy].
{ assert(Copy:Yer a).
{ exact(proj1(YHu start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_introl CopyOp))))). }
assert(Fa:eval a Yaq=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(YiBx input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec(w2n b)84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a Yaq=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(Yg6 start x bs tx msg fence first Full Stack Own)as(Resv&_).
assert(Ra:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg&Rt&All).
exists reg;split;[exact(Ya4 x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX(conj Lx(conj Keys Targets))a u eq_refl Site Fa Body ltac:(rewrite End in Cut;exact Cut)ev rec tail Chain Ra)as(Cache&_).
pose proof ActWarm as(e&r&aa&ak&_&_&_&Link).
pose proof(proj1(proj1 Link))as Event;unfold YF in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as<-.
destruct(Yi35 input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak D Site(proj2 Link)Cache)as(Head&CacheGap).
exact(Yi1L input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut)Head CacheGap). }
assert(Target:YjA bs tx msg fence first x ev).
{ destruct(classic(YtU x ev rec tail))as[Saved|Missing].
- exact(YuP x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(Yu3 head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yu4 head bs msg x ev rec tail Targets Chain Missing). }
pose proof(Ypd bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YX5 x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)as(_&Links&W1&W2).
pose proof(Yjz input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first D Site(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec(w2n b)85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi2Y input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(YfA bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)FloorR LeftJ RightJ(Yi2z input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks(YfA bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(YiHf input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first D Site Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm FloorR Cells(Yi0K input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;rewrite End in Cut;exact Cut) (Yi2O input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (Yi2X start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(YiG1 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(YiFx input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(YiFq input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(YiFl msg 32 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(Ya4 x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(YiFb input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:Yhyu a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:YiFY a(w2n b)ev lower msg).
{ refine(YiFc input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfA bs tx msg fence first x a ev eq_refl Target)Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:YiG2 a(w2n b)ev rec msg).
{ intros h AtH En.
exact(YiFf input ctxt s0 k lower a u h(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut)ValueCall(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfA bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(YiFa input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfA bs tx msg fence first x a ev eq_refl Target)Root(YiFt input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiFz input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiG3 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec(w2n b)255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yaq=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:Yi3v a ev msg).
{ destruct Fields255 as(rt&stk&rest&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&c&d&Bal&_).
exact(Yi3B x a ev msg rec eq_refl Packet(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(Yi3w input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut)CallLayout Links(YfA bs tx msg fence first x a ev eq_refl Target)Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold YPU,Yo9 in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(YiET input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena bs rp rs rn ro ra tx rl rg msg fence first ActWarm(proj1(proj2(proj2 CallLayout))) (YfA bs tx msg fence first x a ev eq_refl Target)Links Jname FloorR). }
exact(YiBg input ctxt s0 k lower a u ev rec(w2n b)bs rp rs rn ro ra tx rl rg msg fence first D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a Yaq=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(Yhz8 input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first(msg+n2w 32)%w D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap(or_intror eq_refl)). }
destruct Classify as[Light|(_&LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(YiHc input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+exact(YiFb input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112(or_introl(conj eq_refl eq_refl))).
+refine(YiHd input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold Yo9 in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:Yer a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(YHu start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(Yi39 start a u ev rec l(w2n b)bs tx msg fence first owns M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Buf Arena Copy Body(Ya4 x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer&Field).
exact(conj Pointer(Field(Yi3A x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr&Msg).
split;[|unfold Yl;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact Msg].
apply(YiHh head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->Ypx head bs msg u).
{ intros((Out&Obs) &_).
refine(YiHG head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold YF in Ap,E;rewrite E in Ap;injection Ap as<-.
rewrite Cur in Cr;injection Cr as<-;pose proof(proj1 Out)as(Et&Rt&_).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy&I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(YiFK a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec Entry Buf Fr Gap). }
refine(YiHU head start a u bs tx msg fence first lower ev rec tail root stack(w2n b) (conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Nest _ Ptr Msg _(Yi0t x a bs tx msg fence first eq_refl Keys)(YiHh head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns(Ya4 x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yer(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YPU;do 7 right;left;exact(conj(eq_sym Q)C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg4j(w2n fp)(globals(Ybj(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4i start s p lower M(Yac _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4q _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End QpV.
Module Qqe.
Import QcKC QbFE Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhc Qb3 QcI Qvx QaF Qa4 QbN Qbq QaR QaH QJ Qab Qer Qjw Qha Qpr QcKR QcKy QpV QcPi QjB QcKx QeC QY QaK QG Qct.
Open Scope N_scope.
Import ListNotations.
Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N) (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).
  Definition YiHk(a:state 64 F)frames(byte:N) := (exists ws item,Yb0 a bs ws item/\sourceBase<=w2n ws/\Ych a ws bs/\ (byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner/\ YbL a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/ ((byte=84 ->Yko a bs pl rows n bo arr tx log builder msg fence first/\Yi1Q a frames) /\ (byte=85 ->Yi2w a bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first frames) /\ (Ycx a bs tx msg fence first frames ->Yi0R a msg frames))).
Definition YiHl:=forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<=clock x ->Live x ->live_history Live head x ->YoA bs tx msg fence first x ->Ypx head bs msg x ->forall a u byte,Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w byte)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->forall ev rec tail,YaH x ev rec tail -> ((byte=84/\Ycx a bs tx msg fence first((ev,rec)::tail)) \/ (byte=85/\exists y j pc,YiHH x y u j pc/\YbZ start x/\ live_history Live head x/\Yan Yar y=true/\Live y)) ->YiHk a((ev,rec)::tail)byte.
Lemma YiHm:reached QG.entry_call start driver head ->w2n bs<=w2n log -> (forall x,Live x ->Yam x bs pl rows n bo arr tx log builder msg fence first) ->YiHl ->Yi1S start head lower bs pl rows n bo arr tx log builder msg fence first(fun x=>payment_history Live head x/\YoA bs tx msg fence first x/\Ypx head bs msg x) /\ YiHi start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time((L&H) &Keys&Targets)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain(or_introl(conj eq_refl R)))as[(ws&item&W&B&P&_)|(Read&_)].
+refine(Yi33 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(Ya4 x a bs tx msg fence first Eq _(Tables x L)).
+exact(Read eq_refl).
- intros x y j Past On Run Next(L&H) (Ly&_)Cut Work Bank Keys Targets pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_&_&End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia)L H Keys Targets a u 85 eq_refl(QY.reached_trans _ _ _ _ _ _ At Here)Fa Body Bound ev rec tail Chain(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws&item&W&B&P&Rows)|(_&Store)].
+destruct(Rows eq_refl)as(floor&kb&address&lo&inner&OK&Facts).
split;[exact(Yi32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(write_guard a bs tx msg fence first((ev,rec)::tail))W B P Gap Facts OK)|].
intros ReservedAt w q(hp&_&_&_&_&Cache)p r I base len Rel d size Seg _.
pose proof(proj2(Yi33 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(Ya4 x a bs tx msg fence first eq_refl _(Tables x L))ReservedAt))as Apart.
exact(Apart hp w q(cache_transfer a(Yj a)hp w q eq_refl eq_refl eq_refl Cache)base len d size(ex_intro _ p(ex_intro _ r(conj I Rel)))Seg).
+exact(Store eq_refl).
Qed.
End Storage.
End Qqe.
Module QcPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz QblH Qb3 QZ QdU QmN QbN QsY Qbz QhM QC0 Qab Qaj QcKX Q6J QnF Qlq QJR QaQ QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiHn(s t:S)ev rec tail l bs tx msg fence first hp more:YaH s ev rec tail ->YON s more ->Y7 t bs tx msg fence first more ->xinv ev rec tail l t ->YgtP s t bs tx msg fence first ev hp ->exists X,Y7 t bs tx msg fence first X/\ (forall b len,more b len ->X b len) /\ forall h d c,Yl t ev 88=panSem.Word h ->Yl t h 0=panSem.Word d ->Yl t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d(8*c).
Proof.
intros C Old Rt(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_& (q&data&n&cap&Slot& (Data&_&Cap) &_&_&_&_&Room&_) &_) &_) &_) (_&Vector).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt q);lia).
destruct(Vector q data cap Slot Data Cap Small)as[(A&D&K)|(_&_&fresh&Post&Yes)].
- exists more;split;[exact Rt|split;[auto|]].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists q,cap;auto 8.
- exists(fun b len=>more b len \/fresh b len);split.
+exact(YiT t bs tx msg fence first more fresh Rt Post).
+split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.
Theorem YiHo(s t:S)ev rec tail l root stack bs tx msg fence first hp:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Ytc s msg ->Ys2 s bs tx msg fence first ->YuD s ->Yfm s t bs tx msg fence first ->YgtP s t bs tx msg fence first ev hp ->rj_inv s ev rec tail l bs tx msg fence first t ->Ytc t msg/\Ys2 t bs tx msg fence first/\YuD t.
Proof.
intros C N(_& (_&Tl&_) &_)Ptr Floor(owns&R&Old)Order Move Headers(Xt& (del&Dt&DC) &Obs).
pose proof Headers as(Del&Log).
pose proof R as(h&_&_&_&H&_&_&_&_&_&MF&FH&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Back:forall b len,YcH t ev b len ->YcH s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(Yi1r s t ev rec tail root stack(Yi1q msg)C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+exact(Floor ev rec tail C ev rec(or_introl eq_refl)b len A).
+unfold Yi1q;lia.
- split.
+destruct(Move owns R)as(more&Rt&Sub).
assert(P:YON s more).
{ intros e c rest K p r I b len Item;exact(Sub b len(Old e c rest K p r I b len Item)). }
destruct(YiHn s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)as(X&RX&InX&Vec).
exists(fun b len=>X b len \/del b len);split.
*exact(YiT t bs tx msg fence first X del RX Dt).
*refine(Yi1r s t ev rec tail root stack(fun b len=>X b len \/del b len)C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len[D|(q&c&S0&Data&Cap&Small&Low& ->)].
++right;exact(proj1(DC ev rec(or_introl eq_refl)b len D)).
++left;exact(Vec q b c S0 Data Cap Small Low).
+refine(Yi1o s t ev rec tail root stack C N Tl Order St Obs _ _).
*intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0&D0&C0)|(_&Size&_)];[exact(Big q d A0 D0 C0)|lia].
*intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n(Old ev rec tail C p r(or_intror I)a n W));lia.
Qed.
Theorem YiHp(start x a u y:S)root stack ev rec tail l bs tx msg fence first hp:Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->YaH x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yvm start x ->Ytc x msg ->Ys2 x bs tx msg fence first ->YuD x ->xinv ev rec tail l a ->Yn a hp ->Yfm a u bs tx msg fence first ->YgtP a u bs tx msg fence first ev hp ->rj_inv a ev rec tail l bs tx msg fence first u ->Yvm start y/\Ytc y msg/\Ys2 y bs tx msg fence first/\YuD y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:YaH a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(YhF x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
destruct(YiHo a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr(YzG x a msg Begin Floor)(YCa x a bs tx msg fence first Begin Own) (YED x a Begin Order)Move Headers J)as(New&Owned&Ord).
destruct J as(Xu&_&Obs).
split.
- refine(Yi3K start x y ev rec tail l Full Chain Time _(Ygk u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yj y)p=memory(Yj x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(YzG u y msg End New)(conj(YCa u y bs tx msg fence first End Owned) (YED u y End Ord))).
Qed.
End QcPt.
Module QcPu.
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
Import Qjc QbYH QbYK QbZ2 QblM QAV QbY6 QbY5 QbZ1 Qbl5 QblJ QblL QbYJ Qbi9 QbiB QdA Qb3 QJD QbiH Qh1 QZ QT Qag Qck Qan QaF Qaa QfC QaG Qah QcL7 QaE QQ Qa9 Qbz Qac Qai Qaq QJ QaV Qab QnF QY Qnl QN Qdf SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiHq input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykq s bs tx msg fence first ev ->Yi1j s ev ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s hp ->YgtS s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(YgtC input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h x site args At Here))as Rel.
destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables&Cov&_).
destruct(Cov hp Hp)as(cursor&Ptr&Grow&_).
assert(Big:Yl s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab&keys&nodes&ord&oc&size&stride&_&_&_& (q&data&count&cap&S& (V0&V8&V16) &_) &_).
rewrite Slot in S;injection S as<-;exact(Ample l data Slot V0). }
destruct(YgtU input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Log Big(fun owns Rt=>Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))) (proj1(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))Ptr Call)as(SlotT&Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above&Rest)];[now left|right;split;[lia|exact Rest]].
Qed.
Theorem YiHr input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykq s bs tx msg fence first ev ->Yi1j s ev ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s hp ->YgtX s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YDT h x site args At Here)as Path.
pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(hp=top)by(unfold Yn in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YgPR s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YgPv s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgQ4 s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base&len&Seg&Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(Y2q input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YgPx input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor) (proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call Pre)as(_&_&Keep).
split;[|split].
- destruct Packet as(tab&keys&nodes&ord&max&size&stride&Pub&_).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))).
- intros base len(d&keys&nodes&ord&c&S0&K&N&O&C&Rest).
destruct Packet as(tab&ok&on&oo&oc&size&stride&Pub&_& (_&_&_&_&Roof) &_).
assert(Sz:Yl z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _(or_intror(or_introl eq_refl)))Pub).
rewrite Sz in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yl z tab i=Yl s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(YiHq input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
Theorem YiHs input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykq s bs tx msg fence first ev ->Yi1j s ev ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s cursor ->YgtX s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSN h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yje u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YgtC input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YLc input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YgoI input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfc s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3P input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y2q input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(cursor=hp)by(unfold Yn in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(Ygtb s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YgSN h x site args(fun u=>YgtS s u ev l hp bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(YgtT s u w ev l hp bs tx msg fence first Pre _ _).
+unfold YgPT,Yl;rewrite(f_equal fst Data:memory w=memory u);auto.
+intros owns Rt;refine(Yje u w bs tx msg fence first owns Rt Dm By _ _).
*intros name _;now rewrite(f_equal snd Data:globals w=globals u).
*intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YLc input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YG9 s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub&Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(YiHq input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ A)C Ent)as Into.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End QcPu.
Module QcPv.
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
Import Qjc QblH QblQ QblT QblL QdA QJD Qb0 Qe0 QdU QaF QbN QbE Qah QcL7 QaE QsY QgZ Qpx QQ Qbz Qac Qai QJ QnF QcPu QeC QN Qdf QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiHt input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YcC bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YuY s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yae s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykq s bs tx msg fence first ev ->YuD s ->YgtP s t bs tx msg fence first ev hp/\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(Yi3S input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Log Buf(proj1(Yi1l s ev rec tail l O Chain X))t Run)). }
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof X as(Live& (Packet&_) &_&Slot).
refine(YgtZ s ev l hp bs tx msg fence first t Slot _).
refine(Ygti s ev rec l hp bs tx msg fence first Yz s t lower Ms(proj1 Live) (reached_root _ _)Fetch Fr Gap(YcS s ev rec Live)Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++ [strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Ygtf input ctxt s0 k Yz s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(YiHr input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(YiHs input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End QcPv.
Module QcPw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QnC Qvy QbSl QbRt Qma QZ Qgz Qhw QmN Qaa QfC QbN QaG Qbz QAt Qcn QcKX QnF Qlq QJR QaQ QN Qa3 Qio Qae Qsf.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Definition pop_origin(u t:S)parent(hp:word 64):Prop:= (forall b len,YeO t parent b len ->YeO u parent b len \/w2n hp<=w2n b) /\ exists l,Yl u parent 88=panSem.Word l/\Yl t parent 88=panSem.Word l/\ forall top,Yn t top ->YgCj u t l(w2n hp)top.
  Definition YiHu(s t:S)ev bs tx msg fence first:=forall owns,Y7 s bs tx msg fence first owns ->YON s owns ->exists more,Y7 t bs tx msg fence first more/\ (forall b len,owns b len ->more b len) /\ (forall b len,YcH t ev b len ->~YcH s ev b len ->more b len).
Lemma YiHv(s t:S)child top ev rec tail root stack bs tx msg fence first hp stop:YaH s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->Yu2 s child top((ev,rec)::tail) ->Ytc s msg ->Ys2 s bs tx msg fence first ->YuD s ->Yn s hp ->Yn t stop ->Ya7 t ev rec ->Yei s t ev rec ->pop_origin s t ev hp ->YiHu s t ev bs tx msg fence first ->Ytc t msg/\Ys2 t bs tx msg fence first/\YuD t.
Proof.
intros Current Nested(_&All&_)Floor(owns&Reg&Seg)Old Ptr Stop(Et&Ct&_)Obs Origin Move.
destruct(Move owns Reg Seg)as(more&New&Sub&Add).
destruct Reg as(h&_&_&_&H&_&_&_&_&_&Room&Limit&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Advance:forall b len,YcH t ev b len ->YcH s ev b len \/w2n hp<=w2n b).
{ destruct Origin as(Del&v&Pre&Post&Vec).
intros b len[I|(l&cap&Slot&Data&Size&Small&Low&Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Stop b cap Data Size Small)as[(D&C)|(Above&_)];[|now right].
left;right;exists v,cap;auto 8. }
destruct Origin as(_&l&Slot&End&Vec).
destruct(Old child top _ Current)as(_& (Big&Prior&Before) &_).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest&Eq);injection Eq as<- <- <-;exact Rest. }
assert(Full:YyV s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqt s t ev rec _ _ C(proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(High:YpI s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Only:forall e q rest,YaH t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YF in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcH t p b len ->YcH s p b len).
{ intros p r I;destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y4h s t ev p r High Fr Above(Full p r I)). }
split.
- intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
+injection Pair as<- <-;destruct(Advance b len Item)as[A|Fresh];[|lia].
exact(Floor child top _ Current ev rec(or_intror(or_introl eq_refl))b len A).
+exact(Floor child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item)).
- split.
+exists more;split;[exact New|].
intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
*injection Pair as<- <-;destruct(classic(YcH s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec(or_intror(or_introl eq_refl))b len A)).
-- exact(Add b len Item Fresh).
*exact(Sub b len(Seg child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item))).
+intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
*intros v d V D Cap;rewrite End in V;injection V as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d Slot D0 C0)|lia].
*split.
-- refine(Yi1m s t tail Prior _ Back).
intros p r I;destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi1n s t ev p r High Fr Above(Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r(or_intror(or_intror I))a n Back));lia.
Qed.
End Cleanup.
End QcPw.
Module QcPx.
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
Import QbxZ Qb3 QbxY QbxP Q97 QZ QU Qmo Qaa Qao QfC QqO QUD QQ QX4 QcPw QeC Qma QN QbAC Qae QwD QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YiHw {F}(x y:state 64 F)ev:=Yl y ev 136=Yl x ev 136/\Yl y ev 88=Yl x ev 88/\ (forall tab,Yl y ev 136=panSem.Word tab ->forall i,i<=80 ->Yl y tab i=Yl x tab i) /\ (forall l,Yl y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yl y l i=Yl x l i).
Lemma YiHx {F}(x y:state 64 F)ev rec:YcF x ev rec -> (forall q,Yev x ev q ->memory y q=memory x q) ->YiHw x y ev.
Proof.
intros(tab&k&n&o&c&z&w&Pub&_& (_&_&_&_&Top) &_)Keep.
assert(D:Yl y ev 136=Yl x ev 136)by(apply Keep;left;exists tab;split;[exact Pub|right;now left]).
assert(L:Yl y ev 88=Yl x ev 88)by(apply Keep;left;exists tab;split;[exact Pub|now left]).
refine(conj D(conj L(conj _ _))).
- intros t Slot i Hi;rewrite D,Pub in Slot;injection Slot as<-.
apply Keep;left;exists tab;split;[exact Pub|right;right;left].
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- intros l Slot i I;rewrite L in Slot.
apply Keep;right;exists l;split;[exact Slot|exists i;split;[destruct I as[->| ->];cbn;auto|reflexivity]].
Qed.
Lemma YiHy {F}(x y:state 64 F)ev:YiHw x y ev ->forall b len,YeO y ev b len ->YeO x ev b len.
Proof.
intros(Pub&_&Copy&_)b len(d&k&n&o&c&S0&K&N&O&C&Rest).
rewrite(Copy d S0)in K,N,O,C by lia.
exists d,k,n,o,c;rewrite<-Pub;auto 8.
Qed.
Lemma YiHz {F}(x y:state 64 F)ev:YiHw x y ev -> (forall b len,YcH y ev b len ->YcH x ev b len) /\ forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_&Slot&_&Copy).
assert(Log:forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite<-Slot,<-(Copy v S0 0),<-(Copy v S0 16)by auto;auto. }
split;[|exact Log].
intros b len[I|(v&c&S0&D&Size&More)].
- left;exact(YiHy x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
Lemma YiI0(s u z t:T)ev rec(hp h endhp:word 64)bs tx msg fence first:YH ev ->YcF u ev rec ->YcF t ev rec ->YiHw s u ev ->YiHw z t ev ->Yn z endhp ->w2n hp<=w2n h -> (forall top,Yn t top ->w2n endhp<=w2n top) ->YhH2 u z ev h ->YhHJ u z bs tx msg fence first ev ->Ycb z t bs tx msg fence first ->pop_origin s t ev hp/\YhHJ s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow(Del&v&Open&Close&Vec)Add Pass.
destruct(YiHz s u ev Prefix)as(Past&Pre).
destruct(YiHz z t ev Suffix)as(Back&Post).
split.
- split.
+intros b len D.
destruct(Del b len(YiHy z t ev Suffix b len D))as[Old|New].
*left;exact(YiHy s u ev Prefix b len Old).
*right;lia.
+destruct Before as(_&_&_&_&_&_&_&_&_&_& (p&d&n&c&P& (D&_&C) &_) &_).
destruct After as(_&_&_&_&_&_&_&_&_&_& (q&e&m&k&Q& (E&_&K) &_) &_).
rewrite Open in P;injection P as<-.
pose proof(proj1(Post q e k Q E K))as H;rewrite Close in H;injection H as<-.
exists v;split;[exact(proj1(Pre v d c Open D C))|split;[exact Q|]].
intros top Ptr b cap Data Size Small.
destruct(Post v b cap Q Data Size)as(_&B&L).
destruct(Vec endhp Stop b cap B L Small)as[(D0&C0)|(A&Z&Min&Extra)].
*left;exact(proj2(Pre v b cap Open D0 C0)).
*right;specialize(Grow top Ptr);split;[lia|split;[lia|split;[exact Min|]]].
destruct Extra as[Big|One];[now left|right;exact(proj2(proj2(Pre v d 1 Open D One)))].
- intros b len A Min.
destruct(YhHK u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+left;exact(Past b len Old).
+now right.
Qed.
Lemma YiI1(s t:T)ev rec hp bs tx msg fence first:YH ev ->YcF t ev rec ->YiHw s t ev ->pop_origin s t ev hp/\YhHJ s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(YiHz s t ev Same)as(Back&Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(YiHy s t ev Same b len A)|].
destruct Packet as(_&_&_&_&_&_&_&_&_&_& (q&d&n&c&P& (D&_&C) &_) &_).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.
Theorem YiI2(s u z t:T)child parent previous bs pl rows n bo arr tx log builder msg fence first frames(hp:word 64):Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,z) ->YcF t parent previous ->YiHw s u parent ->YiHw z t parent -> (forall h,Yn u h ->w2n hp<=w2n h) -> (forall endhp top,Yn z endhp ->Yn t top ->w2n endhp<=w2n top) ->Ycb z t bs tx msg fence first ->pop_origin s t parent hp/\YhHJ s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf6W u z h M Ptr Al Limit Run)as(top&P&A&Span).
exact(YiI0 s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix P(Low h Ptr) (fun last=>Grow top last P) (YhHI u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run) (YhHL u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor Run)Pass).
Qed.
End QcPx.
Module QcPy.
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
Import Qlz QbxZ Qb3 QJD Qbix QZ QU Qmo QmN Qao QfC QbN QqO QUD QQ Qlq QcPw QcPx QJR QeC QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiI3(s u:T)child top parent prev rest bs tx msg fence first:YaH s child top((parent,prev)::rest) ->Ytc s msg ->Ys2 s bs tx msg fence first ->YH parent ->YcF u parent prev ->YiHw s u parent ->Yfm s u bs tx msg fence first ->Ycx u bs tx msg fence first[(parent,prev)] /\ Ykq u bs tx msg fence first parent.
Proof.
intros C Floor(owns&R&Seg)Fr Full Same Pass.
destruct(Pass owns R)as(more&Ru&Sub).
destruct(YiHz s u parent Same)as(Back&_).
assert(Both:forall b len,YcH u parent b len ->more b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)|exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:YcH u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists more;auto].
Qed.
Theorem YiI4(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaH s child top((parent,prev)::rest) ->Ytc s msg ->Ys2 s bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->YcF u parent prev ->YcF t parent prev ->mapped u ->Ya u(strlit "child")child ->Yex u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydm,u)=(None,z) ->YiHw s u parent ->YiHw z t parent -> (forall hp h,Yn s hp ->Yn u h ->w2n hp<=w2n h) -> (forall endhp stop,Yn z endhp ->Yn t stop ->w2n endhp<=w2n stop) ->Yfm s u bs tx msg fence first ->Ycb z t bs tx msg fence first ->Yfm s t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl z msg i=Yl u msg i) /\ (forall hp,Yn s hp ->pop_origin s t parent hp) /\ YhHJ s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(YiI3 s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&LogSpace).
destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(Yfz3 u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)as(Logs&Base).
destruct(Ygpc u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Logs Base Run)as(Move&Words).
split.
- intros owns R;destruct(Pass owns R)as(more&U&Sub).
exists more;exact(conj(End more(Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,Yn s hp ->pop_origin s t parent hp/\YhHJ s t bs tx msg fence first parent).
{ intros hp P;exact(YiI2 s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]hp Chain(or_introl eq_refl)Full M Fr Gap Ch(proj1(proj1 I))I Logs Base Run Next Prefix Suffix(fun p=>Low hp p P)Grow End). }
destruct Own as(_& (hp&_&_&_&P&_) &_).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
Qed.
End QcPy.
Module QcPz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qlz QbkK QbwG QmN QfC QnF QcPw QaQ QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma YiI5 {F}(s t:state 64 F)ev rec bs tx msg fence first hp stop:YcF s ev rec ->YcF t ev rec ->Yn t stop ->Yi1j s ev ->pop_origin s t ev hp ->Yfm s t bs tx msg fence first -> (forall b len,YcH t ev b len ->24<=len ->YcH s ev b len \/ (w2n msg+176<=w2n b/\exists owns,Y7 t bs tx msg fence first owns/\owns b len)) ->YiHu s t ev bs tx msg fence first.
Proof.
intros(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_) (tab&k&n&o&c&z&w&Pub&Ready&_)Ptr Big(_&l&Pre&Post&Vec)Pass Growth owns R Seg.
destruct(Pass owns R)as(more&T&Sub).
exists(fun b len=>more b len \/(YcH t ev b len/\~YcH s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(Ygre t bs tx msg fence first more _ T _).
intros b len[I|(A&New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v&cap&Slot&Data&Size&Small&Low& ->)].
- exact(proj1(YhEw t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D&C)|(_&_&_& [Min|One])].
+exfalso;apply New;right;exists l,cap;auto 8.
+lia.
+rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_&Back)];[contradiction|exact Back].
Qed.
End QcPz.
Module QcQ0.
Import Qji QcP1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei QYz Qvy Qlz QbxZ Qbvp Qbzg QbwH Qbzi QcI QZ Qaw Qgz Qhw Qaa Qcp FrameIterationWork Qa4 Qao QfC QbN Qah Qcm Qbq QaR QQ QaH Qbz Qac QC0 Qai Qcn QJ QnF Qlq QcPz QcPw QJR Qma Qni QY QN QG Qio Qae Qsf.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiI6(y:T)frames:packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec]tail IH];[exact(fun h=>h)|].
intros(_&Old&High);exact(conj(IH Old)High).
Qed.
Definition YiI7(x y:T)bs tx msg fence first parent prev(rest:list(word 64*word 64)):=YcF y parent prev/\ (forall p r,List.In(p,r)rest ->YhKf x y p) /\ Yfm x y bs tx msg fence first/\ (forall hp,Yn x hp ->pop_origin x y parent hp) /\ YhHJ x y bs tx msg fence first parent.
Lemma YiI8 input ctxt s0 k cut head bs tx msg fence first(x y:T)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<=clock y ->YbZ start x ->YbH(dec_clock x)y j ->Yvm start x ->Ytc x msg ->Ys2 x bs tx msg fence first ->YuD x -> (forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya7 y parent prev ->Yei x y parent prev ->Yl y msg 32=Yl x msg 32/\YiI7 x y bs tx msg fence first parent prev rest) ->Yl y msg 32=Yl x msg 32/\Yvm start y/\Ytc y msg/\Ys2 y bs tx msg fence first/\YuD y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiF9 input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yei x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaH x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ymd _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaL _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya7 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(Target&Parent&Keep&Pass&Origin&New).
split;[exact Target|].
pose proof Own as(_& (hp&_&_&_&Hp&_) &_).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old&_&Packet&_) & (l&Place&Slot) &_).
assert(Placed:YDQ y parent prev l/\Yl y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+rewrite<-B;unfold Yl;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+rewrite<-Size;unfold Yl;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_&v&Open&Close&_);rewrite Slot in Open;injection Open as<-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Ct:YaH y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T0);injection T0 as<- <- <-.
exact(Yqt x y parent prev _ _ More(proj1(YqG _ _ _ _ _ Sub))Obs). }
pose proof Own as(owns&R&_).
destruct(Pass owns R)as(_& (stop&_&_&_&Stop&_) &_).
destruct(Order child rec _ C)as(_& (Big&_) &_).
pose proof(YiI5 x y parent prev bs tx msg fence first hp stop(proj1(proj2 Packet)parent prev(or_introl eq_refl))Parent Stop Big Origin Pass New)as Move.
pose proof(YiHv x y child rec parent prev rest root _ bs tx msg fence first hp stop C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Ycl head x Pre))).
assert(Tail:YyV y rest).
{ refine(Yf8a x y root stack0 parent prev rest hp Sub(fun p r I=>proj1(proj2 Packet)p r(or_intror I))Hp(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YNX YR(dec_clock x)y low _(proj1 Mx)_ _ _ A Run Logic.I);vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite Yo in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(YiI6 y _(proj2(proj2 Post)parent prev rest Ct))as Ord.
pose proof(YhEx y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(YhKd start x y(cut+1)child rec parent prev rest M(Yac _ _ _ D)U P ltac:(lia)ltac:(lia)Full C Obs St R9(conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End QcQ0.
Module QcQ1.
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
Import Qlz QcPx QJD Qbzx QbbU QU Qmo Qao QfC QbN QqO QUD QQ QnF Qlq QcPy QJR Qma QN Qat Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiI9(s u z:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaH s child top((parent,prev)::rest) ->Ytc s msg ->Ys2 s bs tx msg fence first ->YuD s ->YH parent ->w2n child+280<=w2n parent ->YcF u parent prev ->mapped u ->Ya u(strlit "child")child ->Yex u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydm,u)=(None,z) ->YiHw s u parent ->Yfm s u bs tx msg fence first ->YcF z parent prev/\ (forall p r,List.In(p,r)rest ->forall b len,YeO s p b len ->forall q,YC b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(YiI3 s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&Logs).
destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
split;[exact(YhLA u z parent prev h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(Yfz3 u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)Logs)as(Log&Base).
destruct(Order child top _ C)as(_& (_&_&Earlier) &_).
destruct(Own)as(owns&R&Seg).
destruct(Pass owns R)as(more&Ru&Sub).
destruct Ru as(h' &_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
intros p r Old b len Part q Cell.
refine(YgWA u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run q(or_intror _)).
pose proof(Seg child top _ C p r(or_intror(or_intror Old))b len(or_introl Part))as A.
destruct(Fit b len(Sub b len A))as(_&_&Roof).
unfold YC in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(YiHz s u parent Prefix)a size Item)as Back.
pose proof(Earlier a size Back p r Old b len(or_introl Part));lia.
Qed.
End QcQ1.
Module QcQ2.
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
Import Qlz Qb3 QU Qmo Qao QfC QbN QqO QUD QQ QwD QnF Qlq QcPy QcQ0 QcQ1 QcPx QJR QaS Qma QN Qat QbAC Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YUz {F}(s u z:state 64 F)parent(rest:list(word 64*word 64)):=memaddrs z=memaddrs u/\ (forall low,YaK low(globals u) ->YaK low(globals z)) /\ (forall p,Yev u parent p ->memory z p=memory u p) /\ (forall p r,List.In(p,r)rest ->forall b len,YeO s p b len ->forall q,YC b len q ->memory z q=memory u q).
Definition YiIA {F}(s t:state 64 F)child parent prev rest bs tx msg fence first:= (YUz s s t parent rest/\Yfm s t bs tx msg fence first) \/exists u z pl rows n bo arr log builder,mapped u/\Ya u(strlit "child")child/\ Yex u parent prev bs pl rows n bo arr tx log builder msg fence first/\ evaluate(Ydm,u)=(None,z) /\ YUz s s u parent rest/\YUz s z t parent rest/\ Yfm s u bs tx msg fence first/\Ycb z t bs tx msg fence first.
Lemma YiIB(s u z:T)parent rest:YUz s u z parent rest ->forall h k,Yn u h ->w2n h<=w2n Yy ->Yn z k ->w2n h<=w2n k.
Proof.
intros(_&Grow&_)h k H Lim K.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Lim))))as(t&P&L&_).
unfold Yn in K;rewrite K in P;injection P as<-;exact L.
Qed.
Lemma YiIC(s t:T)parent prev rest bs tx msg fence first:YH parent ->YcF s parent prev ->YUz s s t parent rest ->Yfm s t bs tx msg fence first ->YiI7 s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before(D&Grow&Words&Park)Pass.
pose proof(YiHx s t parent prev Before Words)as Band.
pose proof(Yop s t parent prev Before D Grow Words)as After.
refine(conj After(conj(fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(YiI1 s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(YiI1 s t parent prev(n2w 0)bs tx msg fence first Fr After Band)).
Qed.
Lemma YiID(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaH s child top((parent,prev)::rest) ->Ytc s msg ->Ys2 s bs tx msg fence first ->YuD s ->YH parent ->w2n child+280<=w2n parent ->YcF s parent prev ->mapped u ->Ya u(strlit "child")child ->Yex u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydm,u)=(None,z) ->YUz s s u parent rest ->YUz s z t parent rest ->Yfm s u bs tx msg fence first ->Ycb z t bs tx msg fence first ->YiI7 s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D&G&Keep&Park).
pose proof Last as(D' &G' &Keep' &Park').
pose proof(YiHx s u parent prev Before Keep)as Prefix.
pose proof(Yop s u parent prev Before D G Keep)as Full.
destruct(YiI9 s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged&Protected).
pose proof(YiHx z t parent prev Merged Keep')as Suffix.
pose proof(Yop z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,Yn s hp ->Yn u h ->w2n hp<=w2n h).
{ destruct Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
intros x h H K;unfold Yn in H;rewrite Ptr in H;injection H as<-.
exact(YiIB s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,Yn z h ->Yn t stop ->w2n h<=w2n stop).
{ destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf6W u z hp M Ptr Al Limit Run)as(h&P&_&_&Hi).
intros k stop H T0;unfold Yn in H;rewrite P in H;injection H as<-.
exact(YiIB s z t parent rest Last h stop P Hi T0). }
destruct(YiI4 s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move&_&Origin&Add).
refine(conj After(conj _(conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
Qed.
End QcQ2.
Module QcQ3.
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
Import QOz Qlz Qb4k Qb3 Qui Qbzi QZ Qaa Qao QfC QbN QC0 QgC QbBu Qlq QcQ2 QeC Qma QN Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiIE(s u z:T)parent prev rest:YcF s parent prev ->YUz s s u parent rest -> (forall p r,List.In(p,r)rest ->forall b len,YeO s p b len ->YeO u p b len) ->YUz u u z parent rest ->YUz s s z parent rest.
Proof.
intros P(D&Grow&Keep&Park)Lift(Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y8C u s parent prev q(Yop s u parent prev P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y8C s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len(Lift p r Old b len Part)q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition pop_transfer {F}(en mid:state 64 F)parent prev rest bs tx msg fence first:=YcF en parent prev/\YUz en en mid parent rest/\ Yfm en mid bs tx msg fence first/\ forall p q,List.In(p,q)rest ->forall b len,YeO en p b len ->YeO mid p b len.
Lemma YiIF(en mid t:T)child parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first ->YiIA mid t child parent prev rest bs tx msg fence first ->YiIA en t child parent prev rest bs tx msg fence first.
Proof.
intros(F&First&Pass&Lift)[(Span&Rest)|(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Span& (D&G&W&Park) &R&End)].
- left;exact(conj(YiIE en mid t parent prev rest F First Lift Span) (YqA en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(YiIE en mid u parent prev rest F First Lift Span) (conj _(conj(YqA en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.
Lemma YiIG(s u:T)parent prev rest bs tx msg fence first:YH parent ->scratchStart<=w2n prev ->YcF s parent prev ->YyV s rest -> (forall p r,List.In(p,r)rest ->YH p) ->YkR s u ->Ycb s u bs tx msg fence first -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YhKf s u p) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames(High&_&D&Grow)Pass Park.
change(w2n Yy)with scratchStart in High.
assert(Span:YUz s s u parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(Yfi s parent prev Full)as Pair.
destruct(Yf8I s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YK6 s parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,YeO s p b len ->YeO u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P&Roof&_).
destruct(Older p r I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yl u p 136=Yl s p 136).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YCc u s p tab b len(eq_trans Slot Pub) (eq_sym Slot)_ A).
intros i[<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;rewrite Yo by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:Yfm s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.
Lemma YiIH(start s u:T)child rec parent prev rest bs tx msg fence first log:YaH s child rec((parent,prev)::rest) ->Yvm start s ->Ys2 s bs tx msg fence first ->YH parent ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)rest ->YH p) ->YkR s u ->Ycb s u bs tx msg fence first ->YJW s u log -> (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO s p b len ->Yerc s log b len) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head(owns&R&Seg)Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiIG s u parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)))as(Base&Size&Roof).
assert(Bound:forall hp,Yn s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yn in H;rewrite Ptr in H;injection H as<-;exact Roof. }
exact(proj2(Journal b len(fun _=>False)Base Size Bound(Clear p r Old b len Part))).
Qed.
End QcQ3.
Module QcQ4.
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
Import Qb3 Qb2 Qgj Qag Qf6 QdZ Qhy QbK Qao QaG QQ Qcn Qab QaS QsB Qnl QN QfN QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiII {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaK low(globals s) ->YaK low(globals t)) /\ (forall a,w2n a<scratchStart ->memory t a=memory s a) /\ (forall a,Ye9 ev rec a ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Lemma YiIJ {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 t ev rec ->evaluate(YxM,s)=(None,t) ->YiII s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YoY en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
destruct(Yux en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low(hp&Ptr&Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(Yje s(set_locals(locals s)u)_ _ _ _ _ _ Rt D Byte Keys(fun a B=>Words a ltac:(lia))).
Qed.
Lemma YiIK {F}(x y:state 64 F)ev rec:Yj y=Yj x ->YiII x y ev rec.
Proof.
intros Eq;refine(conj(f_equal(@memaddrs 64 F)Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal(@globals 64 F)Eq:globals y=globals x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- intros;apply Ya4;exact Eq.
Qed.
Lemma YiIL {F}(x y z:state 64 F)ev rec:YiII x y ev rec ->YiII y z ev rec ->YiII x z ev rec.
Proof.
intros(D&G&W&H&R)(D' &G' &W' &H' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))(conj(fun a B=>eq_trans(H' a B)(H a B))_)))).
intros bs tx msg fence first;apply(Yfc x y z);auto.
Qed.
Lemma YiIM {F}(z y:state 64 F)ev rec:mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 y ev rec -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->YiII z y ev rec.
Proof.
intros M Fr Low Gap St[Eq|(h&u&H&Run&Y)].
- exact(YiIK z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(Su:Ya7 u ev rec)by(change(Ya7(Yj u)ev rec);now rewrite<-Y).
exact(YiIL z h y ev rec(YiIK z h ev rec H) (YiIL h u y ev rec(YiIJ h u ev rec Mh Fr Low Gap Su Run) (YiIK u y ev rec Y))).
Qed.
End QcQ4.
Module QcQ5.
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
Import Qb3 Q94 Qao QcQ4 QaS Qpz Qnl QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition pop_word(ev rec a:word 64):=w2n a+8<=scratchStart \/ (w2n rec+104<=w2n a/\w2n a<w2n ev/\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Definition pop_tail {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaK low(globals s) ->YaK low(globals t)) /\ (forall a,pop_word ev rec a ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Lemma YiIN {F}(s t:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YiII s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap(D&G&Heap&Keep&R).
refine(conj D(conj G(conj _ R))).
intros a[B|H];[apply Heap;lia|exact(Keep a(proj1(proj2(YfLj ev rec a Fr Low Gap H))))].
Qed.
Lemma YiIO {F}(x y z:state 64 F)ev rec:pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D&G&W&R)(D' &G' &W' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))_))).
intros bs tx msg fence first;apply(Yfc x y z);auto.
Qed.
Lemma YiIP {F}(s t:state 64 F)ev rec:memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low(hp&Ptr&Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(Yje s t _ _ _ _ _ _ Rt D B K(fun a A=>W a(or_introl A))).
Qed.
End QcQ5.
Module QcQ6.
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
Import extra.
Import alist.
Import Qb3 QUP QZ QBm QT8 QC5 Qaa Qao Qakd Qake QfC QaG QQ QUm QxP QSy QcQ2 QcQ5 QaS Qma QN Qat Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition YiIQ {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaK low(globals s) ->YaK low(globals t)) /\ (forall a,pop_word ev rec a -> (YaK(w2n a+8)(globals s) \/scratchStart<=w2n a) ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Lemma YiIR {F}(s t:state 64 F)ev rec:pop_tail s t ev rec ->YiIQ s t ev rec.
Proof. intros(D&G&W&P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.
Lemma YiIS ev rec a i:YH ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros(Lo&Hi&_)Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_&Small&_)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.
Lemma YiIT {F}(s t:state 64 F)ev rec r:code s=Yi ->YF s ev ->YH ev ->evaluate(YoR,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiIP s t ev rec D B(fun k _=>Y95 s t r k C Run)_).
intros a A;apply(YNF s t ev r C Ev Run).
intros i I;apply(YiIS ev rec a i Fr A);cbn in I;lia.
Qed.
Lemma YiIU {F}(s t:state 64 F)ev rec hp empty:mapped s ->YH ev ->YF s ev ->Yn s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s ev 216=panSem.Word(n2w 0) ->evaluate(YpF,s)=(None,t) ->YiIQ s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(YiIS ev rec a j Fr A);cbn in J;lia. }
destruct(Ydf5 s t M Run)as(len&N&Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNK s t ev empty(proj1 M)N Ev Emp Run)as(Gl&Keep).
apply YiIR;apply(YiIP s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof(YUH s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(YdeM s t ev hp len(n2w 0)(proj1 M)Ev Ptr Hi Lo ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit Run)as(Keys&Span&_&_&_&Keep).
change(w2n Yy)with scratchStart in Span.
assert(Stop:Yn t(YdeH hp len))by(unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+intros l(h&Ph&Lim);unfold Yn in Ptr;rewrite Ptr in Ph;injection Ph as<-.
exists(YdeH hp len);split;[exact Stop|change(w2n Yy)with scratchStart;lia].
+intros a A H;refine(Keep a _(Away a A)).
destruct H as[(h&Ph&Lim)|High];[left|right;lia].
unfold Yn in Ptr;rewrite Ptr in Ph;injection Ph as<-;lia.
+intros bs tx msg fence first owns Rt.
refine(YGl s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
*unfold YdeH,Yab;apply aligned_align.
*change(w2n Yy)with scratchStart;lia.
*now rewrite Keys,FLOOKUP_UPDATE.
*now rewrite Keys,FLOOKUP_UPDATE.
*intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.
Lemma YiIV {F}(x s t:state 64 F)parent prev rest hp:YH parent ->YcF s parent prev ->Yn s hp ->w2n hp<=scratchStart -> (forall p r,List.In(p,r)rest ->forall b len,YeO x p b len ->forall a,YC b len a ->YaK(w2n a+8)(globals s)) ->YiIQ s t parent prev ->YUz x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older(D&Grow&Keep&_).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(YzP s parent prev hp a(Yfi s parent prev Full)Fr Ptr A)as[H|H].
+apply Keep;[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yy)with scratchStart;lia].
+refine(Keep a(or_intror H)(or_intror _)).
pose proof Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
destruct H as[(_&_&S)|[->| ->]];[exact S| |];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros p r Old b len Part a Cell.
pose proof(Older p r Old b len Part a Cell)as Fit.
apply Keep;[left|now left].
destruct Fit as(h&_&L&B);change(w2n h<=scratchStart)in B;lia.
Qed.
End QcQ6.
Module QcQ7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qlk QOz QeU Qb3 Qbzf Qbzs QZ Qao QfC QaY QQ QdM QwD QAt Qaz QbBu QbAf Qcn QJ QcQ6 QcQ2 QCf Qma QgH QmL Qnl QN Qat Qap Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Lemma YiIW(s t:S)args ev rec r:mapped s ->YH ev ->Ya7 s ev rec ->Yi5 s ev ->YG2 s ev rec ->YcF s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->globals t=globals s/\ (forall a,Yev s ev a ->memory t a=memory s a) /\ (forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit(l&Slot&Place)Full Run Flow.
destruct(YhKc s t args ev rec r M Fr St Fit Run Flow)as(-> &G&_).
split;[exact G|].
destruct St as(Ev&Cur&Empty&base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest).
unfold Yi5,Ybn in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YaB YE(discard "stack_push" args)s)as(k&W).
destruct(YBE _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&j&A&L&Body&_& -> &_).
assert(Enter:QJ.entry_call s(strlit "stack_push")args body ls sh)by(exists vs;exact(conj A(conj L(YerG _ _ _ _ _ Run)))).
destruct(YEj s args body ls sh(proj1 M)Enter)as(-> &Width).
pose proof(Y0z(set_locals ls(dec_clock s))z ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit)(proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Body)as Keep.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(Yfi s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+assert(Apart:(forall q,Yl s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YTM s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold YmA;lia.
+destruct(Yf8u s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
apply(YiIS ev rec a 16 Fr(or_introl Below));lia.
- intros a A0;apply Keep;[unfold YmA;lia|apply(YiIS ev rec a 16 Fr(or_introl A0));lia].
Qed.
Lemma YiIX(x s u t:S)args ev rec rest r:mapped u ->YH ev ->Ya7 u ev rec ->Yi5 u ev ->YG2 u ev rec ->YcF s ev rec -> (forall p q,List.In(p,q)rest ->forall b len,YeO x p b len ->w2n b+len<=scratchStart) ->YUz x s u ev rest ->evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\ YUz x s t ev rest/\forall bs tx msg fence first,Ycb u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old(D&Grow&W&Park)Run Flow.
pose proof(Yop s u ev rec P D Grow W)as Pu.
destruct(YiIW u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G&Words&Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+now rewrite G.
+intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(Y8C u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b(Y8C s u ev rec b P W B)).
+intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold YC in A;lia.
- intros bs tx msg fence first owns Rt.
refine(Yje u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End QcQ7.
Module QcQ8.
Import Qad.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qb3 Qbzs Qbzt QZ QBm QC5 Qyh Qao QfC Qvq QaY Qvg QQ QWx QzF QuO QtH Qcn QcQ6 QcQ7 QcQ2 QaS QCf Qma QN Qat Qa3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Definition YiIY(x s:S) (rest:list(word 64*word 64)):=forall p r,List.In(p,r)rest ->forall b len,YeO x p b len ->forall a,YC b len a ->YaK(w2n a+8)(globals s).
Theorem YiIZ(x s t:S)p ev rec rest r hp: (p=YBc \/p=YuW) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->Yn s hp ->w2n hp<=scratchStart ->Yl s ev 216=panSem.Word(n2w 0) ->Yi5 s ev ->YG2 s ev rec ->YcF s ev rec ->YiIY x s rest -> (forall p0 q,List.In(p0,q)rest ->forall b len,YeO x p0 b len ->w2n b+len<=scratchStart) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUz x s t ev rest/\forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq YpF(YAl p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqv YpF(YAl p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&Data&Push).
pose proof St as(Ev&Cur& (empty&Emp) &Pl).
pose proof(YiIU s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(YiIV x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(YfRv s u ev rec hp empty M Ev Fr(or_introl Zero)Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys YpF s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
pose proof(YfS9 s u ev rec St W K)as Su.
assert(Fu:Yi5 u ev).
{ unfold Yi5,Ybn,Yl in*;rewrite !W by(unfold hcell,YdIC;tauto);exact Fit. }
assert(Lu:YG2 u ev rec).
{ refine(YhL1 s u ev rec _ Log);intros i[->|[->| ->]];unfold Yl.
- apply W;unfold hcell,YdIC;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,YdIC;tauto. }
assert(Args:exists args,YAl p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists[YZ3 0]|exists[YZ3 1]];reflexivity. }
destruct Args as(args&Eq);rewrite Eq in Push.
destruct(YiIX x s u t args ev rec rest r(YI _ _ _ _ Data M)Fr Su Fu Lu Full Bound Span Push Flow)as(Heap&End&Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yy)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(Yfc s u t);[exact(proj2(proj2(proj2 Alloc))_ _ _ _ _)|apply Pass]].
Qed.
End QcQ8.
Module QcQ9.
Import Qaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qlz Qbzs Qbzt QZ QBm QC5 Qao QfC QQ QuO QtH QbBu Qcn QcQ6 QcQ8 QcQ2 QCf Qma QN Qat Qa3 Q8T Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
  Lemma YiIa(x s u v:S)ev rec rest:YcF s ev rec ->YUz x s u ev rest ->YUz x u v ev rest ->YUz x s v ev rest.
Proof.
intros P(D&Grow&Keep&Park) (Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y8C u s ev rec q(Yop s u ev rec P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y8C s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition Y2j(s:S)ev rec:=Ya7 s ev rec/\Yi5 s ev/\YG2 s ev rec/\ Yl s ev 216=panSem.Word(n2w 0).
Lemma YiIb(s t:S)ev rec:Y2j s ev rec ->YOz s t ->parent_fields s t ev ->Yl t ev 88=Yl s ev 88 ->Y2j t ev rec.
Proof.
intros(St&Fit&Log&Zero)Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->Yl t ev i=Yl s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold YBp;cbn;lia]. }
refine(conj(YfS9 s t ev rec St(YfRm _ _ _ F)Keys)(conj _(conj _ _))).
- unfold Yi5,Ybn in*;rewrite !K by tauto;exact Fit.
- refine(YhL1 s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.
Theorem YiIc(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->Y2j s ev rec ->YcF s ev rec -> (forall p q,List.In(p,q)rest ->forall b len,YeO s p b len ->w2n b+len<=w2n hp) ->w2n msg+176<=w2n hp -> (forall a,evaluate(Yiw,s)=(None,a) ->Yl a msg 32=Yl s msg 32/\ (forall p,scratchStart<=w2n p ->memory a p=memory s p) /\ YUz s s a ev rest/\Yfm s a bs tx msg fence first) ->evaluate(Ykj,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t msg 32=Yl s msg 32/\YiIA s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(Yqv Yiw _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqv YWO _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqv Yqz _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target&High&Span&Pass).
assert(H:forall i,i<=232 ->Yl a ev i=Yl s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:Y2j a ev rec).
{ refine(YiIb s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold YBp in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:Y2j c ev rec).
{ refine(YiIb a c ev rec Ra(fun k _=>Y95 a c None k(proj1 Ma)Account) (YfRq a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YNF a c ev None(proj1 Ma)Ev Account).
intros j J;apply YfRj;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yn a hp)by(unfold Yn;rewrite(YfS2 Yiw s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yn c hp)by(unfold Yn;rewrite(Y95 a c None _(proj1 Ma)Account);exact Pa).
assert(Old:forall u:S,Yn u hp ->YiIY s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold YC in Cell;change(w2n Yy)with scratchStart;lia. }
pose proof Span as(D&G&W&_).
pose proof(Yop s a ev rec Full D G W)as Fa.
pose proof(YiIT a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YiIV s a c ev rec rest hp Fr Fa Pa Hi(Old a Pa)(YiIR a c ev rec Tail))as Ac.
pose proof(YiIa s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc&Gc&Wc&_).
pose proof(Yop s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St&Fit&Log&Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,YeO s p d len ->w2n d+len<=scratchStart)by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(YiIZ s c t YBc ev rec rest r hp(or_introl eq_refl) (YI _ _ _ _ Account Ma)Fr Low Gap St Pc Hi Zero Fit Log Fc(Old c Pc)Bound End Flow)as(Heap&Ct&Last).
split.
{ rewrite<-Target;unfold Yl.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(YiIa s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more&Ra0&Sub).
exists more;exact(conj(Last bs tx msg fence first more(proj2(proj2(proj2 Tail))bs tx msg fence first more Ra0))Sub).
Qed.
End QcQ9.
Module QcQA.
Import QZ Qaa.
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
Import Qb3 QUP QDY Qaz1 Qh8 Qb0 QH5 QT QU QxH Qao QfC QQ QuO QbDo Qaz QtH QcQ9 QcQ2 Qma Qnl QaQ QN Qat Qap Qae QCc.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import ListNotations.
  Lemma YiId {F}(s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop):mapped s ->Ya s(strlit "child")child ->YH child ->YqK s child ->Ybh s child msg ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->evaluate(Yiw,s)=(None,t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A&B)|(bound&account&storage&Access&_)].
- destruct(YaB YE Yiw s)as(k&Debit).
destruct(YeWh s t child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
exact(conj(Yje s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a)) (conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp&old&fresh&warm&_&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_).
destruct(YV8 s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_&AR&SR).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB YE(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfQj en last bs tx msg fence first owns child bound account storage ret k M Name Fr(Yi2 s en bound child account storage eq_refl Access)Links(Yje s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))Bs Tx Msg Body Debit)as(_&Post&Keep&Write&_).
split.
+refine(Yje last(set_locals(locals s)last)_ _ _ _ _ _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+split;[exact Keep|].
intros a High;apply Write;intros[A|A];change(w2n hp<=scratchStart)in Hi.
*pose proof(YeWk _ _ _ AR a A);lia.
*pose proof(YeWk _ _ _ SR a A);lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiIe(s:S)ev rec(rest:list(word 64*word 64))bs tx msg fence first:=exists owns,Y7 s bs tx msg fence first owns/\ owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,YeO s p b len ->owns b len.
Theorem YiIf(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->Y2j s ev rec ->YcF s ev rec ->Ya s(strlit "child")child ->YH child ->YqK s child ->Ybh s child msg ->YiIe s ev rec rest bs tx msg fence first ->evaluate(Ykj,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t msg 32=Yl s msg 32/\YiIA s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links(owns&Rt&Bs&Tx&Msg&Older)Run Flow.
pose proof Rt as(h0&_&_&_&H0&_&_&_&_&FM&MF&FH&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
refine(YiIc s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia)_ Run Flow).
- intros p q I b len L.
pose proof Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(proj2(proj2(Bounds b len(Older p q(or_intror I)b len L)))).
- intros a Call.
destruct(YiId s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)as(_&Keep&High).
split.
{ unfold Yl;apply(Keep fence(w2n first-w2n fence)_ Msg).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
*intros l(h&H&B);exists h;rewrite(YfS2 Yiw s a None(proj1 M)(or_introl eq_refl)Call);auto.
*intros w W;pose proof(Yfi s ev rec Full)as Pair.
destruct(YzP s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(YK6 s ev rec hp w Pair Fr Ptr W Old)as(b&len&Seg&Cell).
exact(Keep b len w(Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
*intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+intros X RX;pose proof(YiT s bs tx msg fence first owns X Rt RX)as Both.
destruct(YiId s a child bs tx msg fence first _ M Ch Fc Rdy Links Both(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post&_).
exact(ex_intro _ _(conj Post(fun b len(I:X b len)=>or_intror I))).
Qed.
End QcQA.
Module QcQB.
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
Import Qb3 QJD Qui QbgZ QZ Qaa Qao QfC QbN QP8 Qab Qlq QcPy QcQ3 QcQA QcPx QJR QeC Qma QaQ QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition Y8G {F}(s:state 64 F)parent prev rest bs tx msg fence first:=Ycx s bs tx msg fence first((parent,prev)::rest) /\ Ykq s bs tx msg fence first parent.
Definition YiIg {F}(s:state 64 F)bs tx msg fence first:=exists owns,Y7 s bs tx msg fence first owns/\ owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence).
Lemma YiIh(s u:T)child rec parent prev rest bs tx msg fence first:YaH s child rec((parent,prev)::rest) ->Ytc s msg ->Ys2 s bs tx msg fence first -> (forall p q,List.In(p,q)((parent,prev)::rest) ->YH p) ->YyV s((parent,prev)::rest) ->YkR s u ->pop_transfer s u parent prev rest bs tx msg fence first ->Y8G u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack(High&_) (Full& (D&Grow&W&_) &Pass&_).
pose proof(Yop s u parent prev Full D Grow W)as Next.
destruct(YiI3 s u child rec parent prev rest bs tx msg fence first C Floor Own(Frames parent prev(or_introl eq_refl))Next(YiHx s u parent prev Full W)Pass)as(_&Logs).
split;[|exact Logs].
destruct Own as(owns&Rt&Seg);destruct(Pass owns Rt)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yy)with scratchStart in High.
assert(Back:YeO s p b len).
{ refine(YCc s u p tab b len Pub _ _ L).
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yo by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q(or_intror I)b len(or_introl Back))) (Floor child rec _ C p q(or_intror I)b len(or_introl Back))).
Qed.
Lemma YiIi(en x:T)parent prev rest bs tx msg fence first:Yj x=Yj(YfO en parent prev) ->Y8G en parent prev rest bs tx msg fence first ->Y8G x parent prev rest bs tx msg fence first/\ (YiIg en bs tx msg fence first ->YiIe x parent prev rest bs tx msg fence first).
Proof.
intros Eq((owns&R&Seg) &Log).
assert(Pass:Ycb en x bs tx msg fence first).
{ apply(Yfc en(YfO en parent prev)x).
- exact(proj1(Ygjs en parent prev bs tx msg fence first)).
- exact(Ya4 _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:Ycx x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold YeO,Yl;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold Ykq,Yl;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above&Q&Rq&A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X&Rx&Bs&Tx&Msg).
destruct Chain as(Q&Rq&A).
exists(fun b n=>X b n \/Q b n).
refine(conj(YiT x bs tx msg fence first X Q(Pass X Rx)Rq) (conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
Qed.
End QcQB.
Module QcQC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters SourceSemantics.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV Qaf Qac QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qa8 Q8z QtD.
Import QTC Q7s.
Import QdJ Qg2 QIE QJC Qwq Qwt Qeu QdB Qe3 Qqu QhG Qhp QcY Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbO Qbh QbC Qa0 QaT Qbl QdQ Qau Qay Qas Qcq Qaa QZ Qab QU Qac QcX QaP.
Import QJz QfJ Qco.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Y8y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya3 s bs pl rows n bo arr tx log builder ->Ya3 t bs pl rows n bo arr tx log builder ->forall hp stop,Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall h a,Yn s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group(_&_&_&_&_&_&_&_&G1&G2&_)hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite G1 in B;injection B as<-;rewrite G2 in U;injection U as<-.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(Yih s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(Older hp _ H);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybq s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YemN s t bs pl rows n bo arr tx log builder hp stop false spec r Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YemN s t bs pl rows n bo arr tx log builder hp stop true _ q Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem YiIj input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcK bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ (Yaw en ->Yaw last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart) (hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkG en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeCz input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Dir Snap ltac:(intros b len R;pose proof(Yvw en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeD2 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd6C input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Y2a en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
apply(Y8y en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte).
intros h0 x Ph;unfold Yn in Ph;rewrite(proj1 Dir)in Ph;injection Ph as<-;exact(Old x).
Qed.
Import Qag QT Qjb.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YiIk input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yaw t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(YemU bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YefD Here));exact Nib. }
destruct(YiIj input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QcQC.
Module QcQD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ Qae QaT Qau Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QJz QwH QtL Qfn Qbs Qaw QT QhJ QaD QbB.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcQC QfJ Qco.
Theorem YiIl input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yaw t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcK bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YwS in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiIk input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Ycc s en eq_refl Links)Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
pose proof(Ycc z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yke _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\ Yaw mid).
{ destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached QG.entry_call start YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(Y2a b mid bs pl rows n bo arr tx log buf extra hp top Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
refine(Y8y b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yn in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
exact(conj Lt(conj Ct(Ycc mid t Result W))).
Qed.
End QcQD.
Module QcQE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QUb Qaj.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q8l Q55 Q7u Q0H Qfn QSQ Qbw QjP QaV.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Definition checked_account_tail:=match Yekl with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example Ye8N:Yekl=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example YelE:prefix_target(Yfv "acct")[strlit "sender"]check=Some Yekl/\ arithmetic_prefix(Yfv "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb2n Qb2q QcFH.
Import Qba QcQD QfJ Qco Qaj Qkh QdJ QcN.
Lemma YIp {F}(s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yaw s ->Yaw t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(Yih s t tx Fl);intros;unfold Yl;now rewrite Mem|split].
- intros spec I;exact(YCx s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yl;now rewrite Mem]|exact(conj(Yij s t hp r Mem Dom Byte R)W)].
Qed.
Theorem YiIm input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Ynx(YpN bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yel9 s tx h ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Yaw s ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya next(strlit "sender")key/\YEg next tx key/\ YcK bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yaw next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct YelE as(Prefix&Pure).
destruct(Yhd _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykr _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9x _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yekm input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite Ye8N in Sub,Seen.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yel9 en tx h).
{ apply(YelA s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhkb input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yaw en).
{ apply(Ycc seen en eq_refl).
exact(YIp s seen Data(YbJ _ _ _ _ Seen) (Qbj.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YiIl input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|exact(Ycc mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcQE.
Module QcQF.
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
Import extra.
Import alist.
Import QaC Qcw QLN QbjP Qbj8 Qui QbgJ QT QU QlD Qv8 Qcr QQ Qac QJ Qab QyO QbN2 QvW QaK QN Qat QJi Qco Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiIn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:let Tables:=fun u:state 64 F=>Yam u bs pl rows n bo arr tx log builder msg fence first in mapped s ->Tables s ->Yaw s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s Yjj en/\ mapped en/\Tables en/\Yaw en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcM hp 32 a ->YC hp 32 a) /\ Ygpo s en bs tx msg fence first hp/\YfW s en tx msg/\YrV s en bs tx msg/\ YkR s en/\YFO s en bs tx msg fence first/\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(YgqG s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ymf _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(Yfug s en bs pl rows n bo arr tx log builder msg fence first hp next R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YOP s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _) (or_intror(YkX bs pl rows n bo arr tx log builder fence first)) (fun a L U _=>Above a L U)Links)as Le.
destruct(Ygpp s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(Ygj0 s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YC.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydf s hp p H Ptr)in Bound;lia].
Qed.
End QcQF.
Module QcQG.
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
Import extra.
Import alist.
Import QaC QfJ Qcw QLN Qbj8 Qbj9 Qb3 Qui QbgI QbjR QbgJ QZ QT QU Qv8 Qcr QQ Qac QJ QaV Qab QFe QcQF Qkf QY QaK QN Qat QJi Qbs Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition Y4s(s t:state 64 F):Prop:=Yaw t/\Ygiw s t/\Ycb s t bs tx msg fence first/\ YFO s t bs tx msg fence first/\YfW s t tx msg.
Definition YiIo(s t:state 64 F)hash:Prop:=Y4s s t/\Ygpo s t bs tx msg fence first hash.
Lemma YiIp(s x y:state 64 F)hash:YiIo s x hash ->Y4s x y ->YiIo s y hash.
Proof.
intros((_&H&P&W&C) &Hash)(L&H' &P' &W' &C').
split;[|intros owns T;exact(P' _(Hash owns T))].
exact(conj L(conj(Ygix s x y H H') (conj(Yfc s x y _ _ _ _ _ P P') (conj(Ygiz s x y bs tx msg fence first P W W') (Yho s x y _ _ C C'))))).
Qed.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YiIq pl rows n bo arr log builder(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->YiIo s x hash ->(forall a,YcM hash 32 a ->YC hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y4s x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->YiIo s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y4s x y) ->Y4s s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YiIn s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret M R Links Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved&Updates&Back).
assert(Initial:YiIo s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YM9 s en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yd3 en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached Yjj en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>YiIo s x hp).
assert(Current:forall x,I x ->Yam x bs pl rows n bo arr tx log builder msg fence first).
{ intros x((_&_&P&_) &_);exact(P(YS bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L&_) &_).
apply(YiIp s x y hp Px).
refine(conj(Ycc x y E L)(conj(YM9 x y(Ynr x y E)) (conj(Ya4 x y _ _ _ _ _ E)(conj _(YgV x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(YgqI en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(YiIp s x y hp Px).
destruct(Ygpq x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P&Rec&Rep).
refine(conj(YuA x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+apply YM9.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
*intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D|intros low(q&Q&Bound)].
exists top;split;[exact T|rewrite(Ydf x p q H Q)in Bound;lia].
+apply(Ygj0 x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIp s x y hp Px(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIp s x y hp Px(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty)). }
exact(proj1(Move fin t(YI _ _ _ _ Run M)Back Pfin)).
Qed.
End Publish.
End QcQG.
Module QcQH.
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
Import extra.
Import alist.
Import QaC QcQE QLN QbXB Qb3 QbgI QbgJ QZ QT QIq QHR QU QQ Qac QJ Qab Qaj QcQG QbMU QaK Qnl QN Qco.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y4s F bs tx msg fence first.
Lemma YiIr(x y:state 64 F):Yaw x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(YIp x y E D B L)(conj _(conj _(conj _(conj _(Y8k x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(Yje x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl)ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold Yl;now rewrite Mem.
Qed.
Lemma YiIs(s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_&H&P&W&C)(L&Hy&Py&Wy&Cy).
exact(conj L(conj(Ygix s x y H Hy) (conj(Yfc s x y bs tx msg fence first P Py) (conj(Ygiz s x y bs tx msg fence first P W Wy)(Yho s x y tx msg C Cy))))).
Qed.
Theorem YiIt(s t:state 64 F)key ret pl rows n bo arr log builder:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(YiIs s x y Sx(YiIr x y(proj1 Sx)E D B)). }
assert(Pt:P t).
{ refine(Y2x s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(Yj y)).
{ intros Sy;exact(Lift y(YiIs s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(_&_&Pass&_);destruct(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzs s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(YyN s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(YiIr s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End QcQH.
Module QcQI.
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
Import extra.
Import alist.
Import QZ QT QQ QZm Qac QJ QaV Qaj QcQH QcQG QN Qco.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y4s F bs tx msg fence first.
Definition clear_effect(s t:state 64 F):Prop:=Step s t/\Yl t tx 32=Yl s tx 32.
Lemma YiIu(s x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->clear_effect s x ->clear_effect s y.
Proof.
intros D M B(X&Cell).
split;[exact(YiIs bs tx msg fence first s x y X(YiIr bs tx msg fence first x y(proj1 X)D M B))|].
rewrite<-Cell;unfold Yl;now rewrite(f_equal fst D:memory y=memory x).
Qed.
Theorem YiIv(s t:state 64 F)ret:mapped s ->Yaw s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) -> (forall b u v value, (b=Yh guestFn_htab_set \/b=Yh guestFn_sk_make \/b=Yh guestFn_jdel) ->reached clear_storage s b u ->mapped u ->clear_effect s u ->evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->clear_effect s t.
Proof.
intros M L Run Writer.
refine(YhoQ s t(clear_effect s)ret M Run _ _ _ _).
- intros x y E;exact(YiIu s x y(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros x y _;exact(YiIu s x y).
- intros b u v value Kind At Eval Prev.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At(path_mapped _ _ _ _ M At)Prev Eval Time)as(Post&Cell).
exact(conj(YiIs bs tx msg fence first s u v(proj1 Prev)Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(YiIr bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End QcQI.
Module QcQJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QfJ QLN QbbE Qb3 QbgI Qb8h QZ QT Q8d Qa2 QU Qdv Qaa QaE QQ Qac QJ Qab Qcy Qb8w QyO QcQI QcQH Qkf Qb3M QmE Qj1 Qb0R Qpt QaK QaQ QN Qat Qau QaT Qae QbC Qa0 QcN Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiIw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YbF s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(J&Cap)Before After Slot T K Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Yeat(Yh guestFn_jdel)s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)as[Early|(en&fin&rv&At&Ev&Ft&Pen&Te&_&Fields&_&hp&next&H&Hen&Aln&Span&BG&TG&_&_&De&Be&Jf)].
{ exact(conj(YiIr bs tx msg fence first s t Links Early Dom Byte) (f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0&_&_&_&_&_&Lim&_&TF&FM&Top&Fit&Bs&Ts&_).
assert(Se:Yl en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:Yaw en).
{ refine(YOP s en bs tx msg fence first hp next base log YP 0 R H Hen(proj1 Span)(or_intror(conj Before After))(or_introl Own)BG TG De Be(N.le_0_l _)(or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h&outer&Ptr&Val&Rs).
change(Yl en tx 32=Word(Yq outer))in Val.
assert(A:tab=Yq outer)by congruence;subst tab.
unfold Yn in Ptr;rewrite Hen in Ptr;injection Ptr as<-.
assert(Target:exists h q,Yn en h/\Yq q=Yq outer/\YaS en h q)by(exists next,outer;auto).
assert(Pres:Ycb s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Yrm s bs tx msg fence first extra base Rt R)as Both.
apply(Yd3 en bs tx msg fence first both extra(fun b len I=>or_introl I)).
refine(YXq s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After(or_intror Own)_ _ De Be(fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(Yf0y en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(YwH en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,Y7 s bs tx msg fence first X ->forall b len a,X b len ->w2n tx<=w2n b ->YC b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybq en tx _ _ spec Tx Member)as(pre&item&post&Fresh& ((_&Sl) &_)).
change(Yl en tx 32=Word(Yq item))in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=outer)by(apply(Ya9 en h2 next item outer Rd(proj1 Rs));congruence).
subst item;change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Clear b len c k O Hit);unfold YC,YU in*;lia.
- destruct Rx as(h3&_&_&_&P3&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in P3;rewrite H in P3;injection P3 as<-.
destruct(Bounds b len O)as(_&_&End);apply Jf;unfold YC in C;lia. }
assert(P:Yn t next).
{ change(Yn(Yj t)next);rewrite Ft;change(Yn fin next).
unfold Yn;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
split.
2:{ unfold Yl;apply(Keep base R tx 72);[left;right;auto|lia|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h0);lia);lia. }
split.
- apply(Ycc fin t Ft).
exact(Yf1Y en fin bs tx msg fence first base spec _ rv Pen ltac:(left;left;left;auto)ltac:(left;right;auto)L Member Se Me Te Ev).
- split;[|split;[|split]].
+apply YM9;split.
*intros a Hi;change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c&len&Seg&C0);pose proof(Yjm en next outer c len Rs Seg);unfold YC in C0;lia.
*split.
-- intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_jdel)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run).
-- split;[exact Dom|].
intros low(h&Ph&Rg);unfold Yn in H;rewrite H in Ph;injection Ph as<-.
exists next;split;[exact P|lia].
+exact(Yfc s fin t bs tx msg fence first(Yfc s en fin bs tx msg fence first Pres Del) (Ya4 fin t bs tx msg fence first Ft)).
+intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia)C).
+refine(Yho s en t tx msg(YgVg s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf)_).
refine(Yho en fin t tx msg _(YgV fin t tx msg Ft)).
exact(YgVf en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen(Del base Pen)Member ltac:(intros sp[->| ->];cbn;lia)Se Me Te(or_intror Ev)).
Qed.
End QcQJ.
Module QcQK.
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
Import QaC QbZm Qb3 QbgI QZ QT Qec Qaa QeG QQ Qa9 QyO QcQI QaK QN Qat Qay Qae Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiIx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Yal bs tx ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(Lo&Hi)Key Run.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(YjT s t(YD bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YC in C;try lia.
assert(O:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold YU in Away;lia. }
split.
2:{ unfold Yl;apply W;rewrite Yo by lia;lia. }
split.
- refine(YOP s t bs tx msg fence first hp hp _(YD bs)64 0 R H T(N.le_refl _) (or_intror(conj Lo Hi))ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+apply YM9;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+exact(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay T Al(conj(N.le_refl _)Lim)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B Keep).
+intros owns Rt b len O Lb a C;apply W;unfold YC in C;lia.
+exact(YgTX s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End QcQK.
Module QcQL.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qb92 QbgI QZ QT Q8d QU Qaa QQ Qcy Qb94 QcQI Qkf QDq QaK Qaxz QaQ QN Qat Qau QbjZ QrE Qay QaT Qae Qa0 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiIy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:let key:=YD bs in mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->w2n key+59<=w2n tx ->Yl s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros key M R Links Gap Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&Top&Fit&Bs&Ts&_&Tx&_&Group&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(Rows spec Member)as(h&r&Ptr&Val&Tr).
change(Yl s tx 24=Word(Yq r))in Val.
assert(A:Yq r=tab)by congruence.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YET _ _ _ 2%nat spec Tx eq_refl)as(q&AtQ& (_&Eq) &Width&_).
change(Yl s tx 24=Word(Yq q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(Ya9 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(Yau r=52)in Width.
assert(Q:Yf1t s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(YgqT s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:Yaw t).
{ exact(Yf20 s t bs tx msg fence first base false spec tab key(n2w 1)ret R ltac:(left;left;left;auto)ltac:(left;right;auto)Links ltac:(discriminate 1)Member Slot M T K V(or_introl Q)Run). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 t bs tx msg fence first extra/\ (forall b len a,extra b len ->YC b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(Yf1v s t bs tx msg fence first spec tab key(n2w 1)ret both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)M(Yrm s bs tx msg fence first extra base Rt R)Member Q Slot T K V Run)as(Fin&Keep&_).
split;[exact(Yd3 t bs tx msg fence first both extra(fun b len I=>or_introl I)Fin)|].
intros b len a O;exact(Keep b len a(or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold Yl;apply(proj2(Post base R)tx 72);[left;right;auto|unfold YC;rewrite Yo by lia;lia]. }
refine(conj L(conj _(conj(fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(YpY s t hp ret M H Al Lim Run)as(Keys&top&P&_&Grow).
apply YM9;split.
+rewrite<-A in T;exact(YM3 s t hp r key(n2w 1)ret(proj1 Tr)H Lim M T K V Run).
+split;[intros k I;apply Keys;cbn[YxW map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
exists top;split;[exact P|lia].
- intros X G b len O _ a;exact(proj2(Post X G)b len a O).
- split.
+unfold Yl;apply(proj2(Post base R)fence(w2n first-w2n fence));[right;auto|].
unfold YC;rewrite Yo by lia;lia.
+intros _;destruct(proj1(Post base R))as(_&_&_&_&_&_&_&_&_&_&_&_&B&D&_).
split;apply(proj1(proj2(L bs tx B D)));cbn;auto 10.
Qed.
End QcQL.
Module QsZ.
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
Import QaC Qbjc Qf7 QT QUl Qb0a Qdv QaE QQ QJ QcQI QcQJ QcQK QcQL QcQG QZd QaK QN QG Qay QE7 Qco.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Definition YiIz {F}(start:state 64 F):Prop:=forall en t bs pl rows n bo arr tx log builder msg fence first ret,reached QG.entry_call start clear_storage en ->mapped en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->YbF en log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->Y4s bs tx msg fence first en t.
Theorem YiJ0 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YiIz(set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links(J&Cap)Before After Run.
pose proof R as(h&_&_&_&_&_&Lim&BL&TL&MF&Ff&Fh&Bs&Ts&_).
set(key:=YD bs).
destruct(YgqW input ctxt s0 k en clear_storage en bs tx log D Root(reached_root _ _)Bs Ts J BL)as(Buf&Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
refine(proj1(YiIv bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu((Lu&_&Pu&_) &Cell)Eval _.
pose proof(Pu(YS bs pl rows n bo arr tx log builder fence first)R)as Ru.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tu&_).
pose proof(proj1 M)as Code.
pose proof(YnC en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(Y3k en u tx Code At Tu)as(tab&arg&_&Field&T&K&V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia)At)as Key.
exact(YiIy u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia)Field T Key V Eval).
- refine(YiIx u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu(conj Low(N.le_trans _ _(w2n tx)Gap ltac:(lia)))_ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(YZv en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
refine(YiIw u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After(eq_trans Cell Slot)Tab Arg Eval).
split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End QsZ.
Module QT1.
Import Base Classical.
Import words.
Import panSem.
Import QaK QbC Qcy Qgo Qco Qa0 QaT Qay QaL QcN Qau.
Open Scope N_scope.
Import ListNotations.
  Lemma YvC {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->w2n(YD bs)+59<=w2n tx ->Yd7 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&B&T&_&Bind&_&Group&_).
destruct(Links bs tx B T)as(Order&Fields&Block).
assert(Row:forall spec,List.In spec tx_rows ->exists item,Yao s tx(record_offset spec)(Yq item) /\ YaS s hp item/\Yau item=record_key_size spec).
{ intros spec I.
destruct(Ybq s tx tx_rows fresh spec Bind I)as(pre&actual&post&Ord&Slot&Width&_).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top&r&H&V&Tr).
assert(E:actual=r)by(apply(Ya9 s hp top actual r Ready(proj1 Tr));pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
subst r;exists actual;refine(conj Slot(conj(conj Ready(proj2 Tr))Width)). }
split.
- assert(I:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Row _ I)as(item&Slot&Tr&Width).
exists hp,item;refine(conj Ptr(conj Slot(conj Tr(conj Width _)))).
pose proof(Order _ _ I(proj2 Slot));lia.
- split;[|exact Block].
destruct(Row(Build_record_table 8 20 24 32) (or_introl eq_refl))as(item&Slot&Tr&Width).
exists hp,item;exact(conj Ptr(conj Slot(conj Tr Width))).
Qed.
End QT1.
Module QcQM.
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
Import Qbw Qbi3 QgL QbY8 QFl QbcI QbgI QT QU Qan QQM Qah Qgo QQ Qdc Qac Qai QRr QJ QaV QT1 Qfn QnN QY QaK QN QtL QG Qay Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YiJ1 input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let opt:=Yh guestFn_get_account in reached QG.entry_call start opt en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw t/\Ygiw en t/\YsS en t bs tx msg fence first/\YgPY en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(YvC en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(Ygnq input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv D Root U P(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))Key New Floor Run Time)as(((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt) &Pass&Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto. }
split;[|exact(conj Pass Rec)].
destruct(YlY en bs tx msg fence first target New(proj2(proj2 Ix)))as(TK&_).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd7y input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite YwS in Site,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(YoN en e tx 8 20 target eq_refl TK)as Tk.
pose proof(reached_trans _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(YaP _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(Yi1 en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(YgYl input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite P0;exact(YMC en t p rv Me P0 Whole).
*apply(Yt1 en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(YfYO en t low rv(proj1 Me)A Whole).
Qed.
End QcQM.
Module QcQN.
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
Import QjI QLN QgL Qbva QFG QdA QFl QbgI QT QU Qan Qah Quh Qm2 Qgo QQ QbM Qac Qai QJ Qaj QcOZ QT1 QcQM QY QaK QN Qdf QG Qay Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiJ2 input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let opt:=Yh guestFn_get_account in reached QG.entry_call start opt en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->Ya en(strlit "addr")target ->Yct bs tx msg fence first en target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw t/\Ygiw en t/\YsS en t bs tx msg fence first/\YfW en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(YvC en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
assert(Q:YiE5 en bs tx target).
{ destruct New as[S|N];[now left|right;exact(YlY en bs tx msg fence first target N(proj2(proj2 Ix)))]. }
pose proof(proj2(YiE6 input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(YiJ1 input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Floor Gap R Links Key Made Run Time)as(L&H&Pass&_).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
assert(Mode:Yem en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2 Ix))Mode)as(Tx&Bl).
split.
2:{ exact(conj(Ygiy input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target D Root(path_mapped _ _ _ _ Map Root)R Tx Key U P Run Time) (conj(YhDh input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv D Root U P Ix Key(or_introl Sep)Floor Run Time)Records)). }
assert(Post:Ybu t bs pl rows n bo arr tx log builder msg fence first).
{ refine(YNY input ctxt s0 k opt en en t rv(fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first)D Root(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))_ _ _ _ Run).
- intros u w Frame L.
exact(Yef u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&L)Heap.
exact(Ysm u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(YftZ input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Root At)U P ltac:(lia)L Floor(Ad target Key)Sep Body). }
destruct Post as((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto.
Qed.
End QcQN.
Module QsV.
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
Import QgL QT QU Qan Qm2 Qai QJ QcQN QcQG QaK QN QG Qay Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiJ3 {F}(start:state 64 F)lower:=forall en t target rv bs pl rows n bo arr tx log builder msg fence first,reached QG.entry_call start(Yh guestFn_get_account)en ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->Ya en(strlit "addr")target -> (YcG bs target \/Ycj en bs tx msg fence first target) ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y4s bs tx msg fence first en t.
Lemma YiJ4 input ctxt s0 k lower bound:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=bound ->YiJ3 start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(QcQN.YiJ2 input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Floor Gap R Links Key New Run(N.le_trans _ _ _ Le Time))as(L&H&Pass&C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End QsV.
Module QcQO.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QfJ Qcw QLN QbjG QbFH QbbE Qb3 QbgJ QbbF QYl QZ QT Q8d QU Qdv Qaa QaE QQ Qac QJ QyO Qb94 QcJw QcH0 Qkf Qb3M QkY QaK QaQ QN Qat Qau QaT Qae Qa0 Qco Qbja QgL Qb92 Qm2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition journal_row(codeWrite:bool):=if codeWrite then Y7x else Build_record_table 16 20 24 32.
Definition YiJ5 {F}(s:state 64 F)bs tx msg fence first key(codeWrite:bool):Prop:=if codeWrite then(exists owns,Y7 s bs tx msg fence first owns/\owns key 32) /\ (forall a,YcM key 32 a ->YC key 32 a)else YcG bs key \/Ycj s bs tx msg fence first key.
Lemma YiJ6 {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YiJ5 s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbF s log ->Yl s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yaw t/\Ycb s t bs tx msg fence first/\YfW s t tx msg/\ YFO s t bs tx msg fence first/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After(J&Cap)Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEH(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yn en next)by(unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,Y7 s bs tx msg fence first X ->X log YP ->Y7 en bs tx msg fence first X).
{ intros X Xs O;refine(YXq s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0&os&fs&ws&Ptr&_&_&Bl&Tx&Fm&Mf&Fh&Bs&Ts&_&_&_&_&_&Bounds).
assert(L:Yaw en).
{ refine(YOP s en bs tx msg fence first hp next base log YP 0 R H Hen(proj1 Span) (or_intror(conj Before After)) (or_introl Own)BG TG De Be(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In(journal_row codeWrite)tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:Yl en tx(record_offset(journal_row codeWrite))=Word tab).
{ pose proof R as(h1&_&_&_&H1&_&_&_&T1&F1&F2&F3&_).
unfold Yn in H1;rewrite H in H1;injection H1 as<-.
rewrite<-Slot;unfold Yl;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row Y7x];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite)Member)as(hr&r&Pr&Sr&Tr).
change(Yl en tx(record_offset(journal_row codeWrite))=Word(Yq r))in Sr.
assert(A:Yq r=tab)by congruence.
unfold Yn in Pr;rewrite Hen in Pr;injection Pr as<-.
assert(Entries:Ycb s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both(Yrm s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(Yd3 en bs tx msg fence first both extra(fun b len I=>or_introl I)P). }
assert(Undo:Yf1t en tab key).
{ destruct codeWrite.
- destruct Input as((X&Rx&O) &Q).
exact(Yf1z en tab key(Yf0v en tab key(Ygq5 en bs tx msg fence first X tab next r key(Entries X Rx)O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen(proj1(L bs tx Bs Ts))_ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(Yci s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(Ycc fin t Ft).
refine(Yf20 en fin bs tx msg fence first base false(journal_row codeWrite)tab key value rv Pen ltac:(left;left;left;auto)ltac:(left;right;auto)L ltac:(discriminate 1)Member Se Me Te Ke Ve(or_introl Undo)Ev). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(Yrm s bs tx msg fence first extra base Rt R))as P.
destruct(Yf1v en fin bs tx msg fence first(journal_row codeWrite)tab key value rv both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P Member Undo Se Te Ke Ve Ev)as(Fin&_).
exact(Yd3 fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YTN fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+pose proof Pen as Re.
refine(Yho s en t tx msg(YgVg s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(Yho en fin t tx msg _(YgV fin t tx msg Ft)).
refine(YgVf en fin bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab rv Re(Post base R)Member ltac:(intros spec[->| ->];destruct codeWrite;cbn;lia)Se Me Te _).
left;exists key,value;auto.
+split.
*intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value a M R Before After J Cap Member Slot T K V(reached_root _ _)Run(ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj(or_introl Low)C))))))).
*exact(YfYb _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value M R Before After J Cap Member Slot T K V(reached_root _ _)Run).
Qed.
End QcQO.
Module QcQP.
Import QaT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qcw Qbj8 QbgI QZ QT QU Qdv QaE QQ Qac QJ QcQO QcQG Qkf QkY QaK QN Qat QrE Qae Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiJ7 {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YiJ5 s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbF s log ->Yl s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y4s bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(YiJ6 s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret M R Links Input Before After Names Slot T K V Run)as(Lt&Pass&Records&W&High).
refine(conj Lt(conj(YM9 s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal&Cap).
destruct R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEH(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit Journal Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byt&_).
destruct(YpY en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys&top&P&_&Grow).
split;[exact High|].
split.
+intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[YxW map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yn in H;rewrite H in Ph;injection Ph as<-.
exists top;split;[unfold Yn;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.
Lemma YiJ8 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam origin bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Ygpo origin s bs tx msg fence first key -> (forall a,YcM key 32 a ->YC key 32 a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbF s log ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y4s bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key/\len=32)).
pose proof(Hash base Orig)as Both.
refine(YiJ7 s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M(Yd3 s bs tx msg fence first both base(fun b len I=>or_introl I)Both)Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
Qed.
End QcQP.
Module QcQQ.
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
Import QOz Qlz Q34 Q63 Qui Qbzi QZ Qaa Qao QfC Qbz QgC QcQ3 QcQ2 QaS QeC Qma QN Qsf Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiJ9 {F}(en mid:state 64 F) (child:word 64):= (forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\ (forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k).
Lemma YiJA {F}(en mid:state 64 F)child(rec:word 64):YH child ->w2n rec<=w2n child -> (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory en a) -> (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->YiJ9 en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply YMZ;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.
Lemma YiJB(en mid:T)child parent prev rest bs tx msg fence first: (forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcF en p r) ->YiJ9 en mid child ->memaddrs mid=memaddrs en -> (forall low,YaK low(globals en) ->YaK low(globals mid)) ->Yfm en mid bs tx msg fence first -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YhKf en mid p) ->pop_transfer en mid parent prev rest bs tx msg fence first/\ forall p r,List.In(p,r)rest ->forall b len,YeO mid p b len ->YeO en p b len.
Proof.
intros Pack(High&_)D Grow Pass Park.
destruct(Pack parent prev(or_introl eq_refl))as(Fr&Low&Full).
assert(Span:YUz en en mid parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(Yfi en parent prev Full)as Pair.
destruct(Yf8I en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YK6 en parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Both:forall p r,List.In(p,r)rest ->forall b len,YeO en p b len<->YeO mid p b len).
{ intros p r I b len.
destruct(Pack p r(or_intror I))as((_&Roof&_) &Base& (tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_&Order&_)).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yl mid p 136=Yl en p 136).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hdr:forall i,List.In i[32;40;48;80] ->Yl mid tab i=Yl en tab i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yo by(pose proof(w2n_lt p);lia);lia. }
split;[exact(YCc mid en p tab b len(eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|exact(YCc en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.
Lemma YiJC(x en:T)root stack child rec parent prev rest bs tx msg fence first:nested_frames root stack((child,rec)::(parent,prev)::rest) ->YyV x((parent,prev)::rest) ->YkR x en ->pop_transfer x en parent prev rest bs tx msg fence first ->forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcF en p r.
Proof.
intros N Pack(High&_) (Full& (D&Grow&W&Park) &_)p r I.
destruct(Ymd _ _ _ _ _ N p r I)as(L&Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as<- <-;exact(Yop x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(Yf8a x en root stack0 parent prev rest hp NP(fun a b J=>Pack a b(or_intror J))H D Grow _(fun a b c len J=>Park a b J c len)p r I).
intros a A;apply High;change(w2n Yy)with scratchStart.
destruct(YaL _ _ _ NP)as(((P&_) &_) &_);lia.
Qed.
End QcQQ.
Module QcQR.
Import Qae.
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
Import extra.
Import alist.
Import QcQE Qlz Qbgh Qbj9 Q63 Qb3 QbjC Qbzi QZ QT QU Qcu Qaa Qao QbAb QaG QQ QJ Qaj QFe QcQQ QeC Qma Qnl QN Qat Qbs Qco Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition publication_frame {F}(en mid:state 64 F)child message bs tx msg fence first(frames:list(word 64*word 64)):=forall x y rv hp len key,reached Qcu.finish_body en(Yh guestFn_set_code)x ->table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->Yl x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yl x message 32=panSem.Word key -> (w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->Ycb en x bs tx msg fence first ->Yaw x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y ->Yl y msg 32=Yl x msg 32/\YiJ9 x y child/\Yfm x y bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->forall b len,YeO en p b len ->forall a,YC b len a ->memory y a=memory x a) /\ Yl y child 160=panSem.Word(n2w 0) /\Yaw y.
Lemma YiJD(en mid:T)child message bs tx msg fence first frames:mapped en ->YF en child ->YH child ->Ycx en bs tx msg fence first frames ->Yaw en ->returned_deposit en en mid child message ->publication_frame en mid child message bs tx msg fence first frames ->Yl mid msg 32=Yl en msg 32/\YiJ9 en mid child/\Yfm en mid bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->YhKf en mid p) /\ Yl mid child 160=panSem.Word(n2w 0) /\Yaw mid.
Proof.
intros M A Fr(owns&R&Seg)Links Ret Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Ygpv en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZI en c x child _ _ Fr Fee Heap)as Step.
destruct(Ygpr en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
assert(Pass:Ycb en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y8S en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32).
{ intro Above;unfold Yl;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass(YuA en x bs tx msg fence first owns _ _ R Step Links)Body MG D B)as(Target& (Wy&Ky) &Reg&Park&Flag&L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold Yl in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&Room&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply YMZ;auto].
+intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(Yje y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
+split.
*intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
*split;[unfold Yl;now rewrite Mem|exact(YIp y mid MG D B L)].
Qed.
End QcQR.
Module QcQS.
Import QsZ QcQH QsV QgL Qm2 Qay QcQP Qdv Qac.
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
Import extra.
Import alist.
Import QaC QZ QT Qcu Qan Qaa Qao QQ QJ QaV Q3d QcQR QcQG QeC QY QaK QN QG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Lemma YiJE {F}(start en mid z:state 64 F)result child message bs pl rows n bo arr tx log builder msg fence first frames:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(result,z) ->YiJ3 start(clock z) ->YiIz start ->w2n(YD bs)+59<=w2n tx ->YbF en log ->(exists floor,YbX bs tx log bo arr floor) ->YH child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Ycx en bs tx msg fence first frames -> (exists key,Yl en message 32=panSem.Word key/\ w2n child+280<=w2n(message+n2w 32)%w/\Ycj en bs tx msg fence first key) ->publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names(floor&Before&Bo&Arr&Tx&_)Fr(sp&Sp&Bound)R(owns&Rt&Seg) (addr&Target&Above&Held)x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(YaP _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as Rx.
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:YcG bs key \/Ycj x bs tx msg fence first key)by(right;exact(Yci en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:Y4s bs tx msg fence first x y).
{ refine(YiIq bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv(clock z)Mx Rx Links Code Len Addr(YfrF start x M Base(reached_trans _ _ _ _ _ _ Reach At))Low Run Time _ _).
2:{ intros b u v w hash[->| ->]Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu&_&Pu&_) &_).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ At Hit))Low Gap(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx)Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(Yci x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu&_&Pu&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
refine(YiIt bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+intros i j r tab value Site Mi(Li&_&Pi&_)Slot T K V Ev.
refine(YiJ7 i j false bs pl rows n bo arr tx log builder msg fence first tab key value r Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
*destruct Readable as[S|N];[now left|right].
exact(Yci u i bs tx msg fence first key Pi(Yci x u bs tx msg fence first key Pu N)).
*exact(YmC Qcu.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))Names).
+intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li&_&Pi&_).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r(reached_trans _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(YmC Qcu.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }
intros u v w tab desc hash Hit Mu((Lu&_) &Hash)Q T K V Slot Body _.
refine(YiJ8 x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w Mu Rx Lu Hash Q Before ltac:(lia)_ Slot T K V Body).
exact(YmC Qcu.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At Hit)Names). }
destruct E as(L&H&P&W&Records).
split;[exact(proj1 Records)|].
destruct(H sp(eq_trans Eq Sp))as(Mem&Keys&_).
destruct Fr as(Floor&Roof&_).
split.
- split;[intros q B;apply Mem;lia|intros k I;apply Keys;cbn in I|-*;tauto].
- split.
+intros Q T;exists Q;split;[exact(P Q T)|auto].
+split.
*intros p r I b size B q C;destruct(Seg p r I b size B)as(O&Lo).
exact(W owns(Pass owns Rt)b size O Lo q C).
*split;[|exact L].
rewrite<-Zero;unfold Yl;apply Mem;assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia.
Qed.
End QcQS.
Module QcQT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjD QQ Qab QaS Qni QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiJF {F}(en sn mid:state 64 F):mapped en ->Yj sn=Yj en ->evaluate(YcE,sn)=(None,mid) ->memaddrs mid=memaddrs en/\ forall low,YaK low(globals en) ->YaK low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite<-(f_equal globals Eq:globals sn=globals en)in A.
refine(YNX YcE sn mid low _(proj1 Ms)_ _ _ A Run Logic.I);vm_compute;reflexivity.
Qed.
End QcQT.
Module QcQU.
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
Import QcQB QcQ3 QcPx QeC Qma QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJG(en mid:T)parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first -> (forall p r,List.In(p,r)rest ->forall b len,YeO mid p b len ->YeO en p b len) ->Y8G en parent prev rest bs tx msg fence first ->YiIg en bs tx msg fence first ->Y8G mid parent prev rest bs tx msg fence first/\ YiIg mid bs tx msg fence first.
Proof.
intros(Full& (_&_&Keep&_) &Pass&_)Back((owns&R&Seg) &Log) (X&RX&Bs&Tx&Msg).
destruct(YiHx en mid parent prev Full Keep)as(H&Slot&Tab&Vec).
split.
2:{ destruct(Pass X RX)as(Y&RY&Sub).
exists Y;exact(conj RY(conj(Sub _ _ Bs)(conj(Sub _ _ Tx)(Sub _ _ Msg)))). }
split.
- destruct(Pass owns R)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p r I b len Part.
assert(Old:YeO en p b len).
{ destruct I as[E|I];[injection E as<- <-|exact(Back p r I b len Part)].
destruct Full as(tab&k&n&o&cap&z&w&Pub&_).
refine(YCc en mid parent tab b len Pub H _ Part).
intros i J;apply Tab;[now rewrite H|cbn in J;lia]. }
destruct(Seg p r I b len Old)as(O&Low);exact(conj(Sub _ _ O)Low).
- intros l data cap L D C Small Low.
rewrite(Vec l L 0(or_introl eq_refl))in D.
rewrite(Vec l L 16(or_intror eq_refl))in C.
rewrite Slot in L.
destruct(Log l data cap L D C Small Low)as(Above&Q&Rq&A).
destruct(Pass Q Rq)as(Y&RY&Sub).
split;[exact Above|exists Y;exact(conj RY(Sub _ _ A))].
Qed.
End QcQU.
Module QcQV.
Import QTJ.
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
Import QN QT QJ Qav SiteTracker.
Import Qck Qadc Qcu QsL.
Local Opaque evaluate Yi.
Local Example finish_lexical_closure:forallb(YaF YdDD Ynj)(functions guestAst)=true/\ forallb(YaF(fun _=>false)Ynj)(functions guestAst)=true/\ excludes_site(fun _=>false)Ynj Qcu.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiJH {F}(en s:state 64 F):code en=Yi ->reached Qcu.finish_body en Yeo s ->lreach Qcu.finish_body en Yeo s.
Proof.
intros C At;destruct finish_lexical_closure as(M&G&R).
exact(YNU _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End QcQV.
Module QcQW.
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
Import extra.
Import alist.
Import Q1q Qui QcI Qh8 QZ QU Qcu QsL Qmo Qaa Qao QbN QaG QaP QQ QP8 QzF Qej QuO QtH Qcn QJ Qab QcQV QN SiteTracker Qa3 QdS QJ3 Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJI {F}(en:state 64 F)child parent:=YqK en child/\ (forall ds a,lreach Qcu.finish_body en Yeo ds ->memory ds=memory en ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp,Yn a hp/\w2n hp<=scratchStart).
Definition YiJJ {F}(en:state 64 F)parent:=Yg8 en parent/\Yl en parent 216=panSem.Word(n2w 0) /\ exists hp,Yn en hp/\w2n hp<=scratchStart.
Lemma YiJK {F}(start x en:state 64 F)child rec parent prev rest hp:YbZ start x ->YaH x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->YH parent ->w2n child<=w2n parent ->Yn x hp ->w2n hp<=scratchStart ->YkR x en ->YiJJ en parent.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&Park&_) (A&B&Ch) (Zero&_)Fr Above Ptr Limit(High&Keys&_&Grow).
pose proof(proj1 Ex)as(E&R&_&Pl).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->Yl en parent i=Yl x parent i).
{ intros i I;apply High;change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(YfSK x en child parent prev rest Pl Above Pk _ _)).
+intros i I;apply Copy;cbn in I;lia.
+intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow(w2n hp) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit))))as(h&H&_&L).
exists h;exact(conj H L).
Qed.
Lemma YiJL {F}(en s v:state 64 F)child parent prev p empty:mapped en ->mapped s ->reached Qcu.finish_body en Yeo s ->YH child ->YH parent ->w2n child<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s=Yj(YfO en parent prev) ->YiJJ en parent ->YiJI en child parent -> (p=Ykj \/p=YlU) ->evaluate(p,s)=(None,v) ->forall i,YnG i ->Yl v parent i=Yl s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame(Pl&Zero&hp&Ptr&Lim) (Ready&Merge)Which Run.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal(@memaddrs _ _)Frame).
assert(Byte:be s=be en)by exact(f_equal(@be _ _)Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal(@globals _ _)Frame:globals s=globals(YfO en parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:Ya7 s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b&h&cap&fp&top&P).
exists b,h,cap,fp,top;unfold Yl;rewrite Mem,!K by discriminate;exact P. }
assert(Room:YrW s parent prev)by(left;unfold Yl;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:Yn s hp)by(unfold Yn;rewrite K by discriminate;exact Ptr).
refine(YfSD s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(YfsL s a child parent Ms Ch Fc Fr Above(YfsM en s child Mem Dom Byte Ready)Call).
- refine(YfSE s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a(YiJH en s(proj1 M)At)Mem Call).
Qed.
End QcQW.
Module QcQX.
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
Import extra.
Import alist.
Import QcQQ Qbzs Qbzt QZ Qao QfC QP8 Qej QtH Qab QcQU QcQW QcQB QcQ3 QcQA QCf Qma QN Qa3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition deposit_effect {F}(en mid:state 64 F)child parent prev rest bs tx msg fence first:=YiJ9 en mid child/\ pop_transfer en mid parent prev rest bs tx msg fence first/\ forall p r,List.In(p,r)rest ->forall b len,YeO mid p b len ->YeO en p b len.
Lemma YiJM(en mid x:S)child parent prev rest bs tx msg fence first:YH child ->YH parent ->w2n child+280<=w2n parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->Yj x=Yj(YfO mid parent prev) ->YiJJ en parent ->Yi5 en parent ->YG2 en parent prev ->Y8G en parent prev rest bs tx msg fence first ->YiIg en bs tx msg fence first ->Yi5 x parent/\YG2 x parent prev/\YcF x parent prev/\ Yg8 x parent/\Yl x parent 216=panSem.Word(n2w 0) /\ Y8G x parent prev rest bs tx msg fence first/\YiIe x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap((High&Keys) &Transfer&Back)Eq((b&sp&cap&fp&top&W) &Z&_)Fit Log Res Roots.
destruct(YiJG en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm&Root).
destruct(YiIi mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx&Own).
pose proof Transfer as(Full& (D&Grow&Cells&_) &_).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->Yl x parent i=Yl en parent i).
{ intros i I;unfold Yl;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold Yi5,Ybn;rewrite !Keep by lia;exact Fit|split].
- refine(YhL1 en x parent prev _ Log);intros;apply Keep;lia.
- split.
+refine(Yop en x parent prev Full(eq_trans(f_equal memaddrs Eq)D)_ _).
*intros l A;destruct(Grow l A)as(h&H&B).
exists h;rewrite(f_equal globals Eq:globals x=globals(YfO mid parent prev)).
cbn[YfO set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
*intros;rewrite Mem;now apply Cells.
+refine(conj _(conj(eq_trans(Keep 216 ltac:(lia))Z)(conj Rx(Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(YfO mid parent prev)).
cbn[YfO set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
Qed.
End QcQX.
Module QcQY.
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
Import extra.
Import alist.
Import QaC QfJ Qb3 QbgZ QP8 QeY Qiv Qab QT1 QaK QN Qay QaT Qae QcN Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiJN {F}(en:state 64 F)bs tx msg fence first:=exists pl rows n bo arr log builder,Ye0 en bs pl rows n bo arr tx log builder msg fence first.
Lemma YiJO(en x:S)parent prev bs pl rows n bo arr tx log builder msg fence first:Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->w2n(YD bs)+59<=w2n tx ->Yj x=Yj(YfO en parent prev) ->YiJN x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
set(u:=YfO en parent prev).
assert(U:Yaw u).
{ intros b t B T;unfold u,YfO in B,T;cbn[set_global set_globals globals]in B,T;rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order&Fields&Block).
assert(Keep:forall h,Yn en h ->Yn u h).
{ intros h H;unfold Yn,u,YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h&r&H&Slot&Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(Yij en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h&r&H&Slot&Tr&W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(Yij en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YS bs pl rows n bo arr tx log builder fence first).
exact(Ya4 u x bs tx msg fence first Eq O(proj1(Ygjs en parent prev bs tx msg fence first)O R)). }
exists pl,rows,n,bo,arr,log,builder;split.
- exact(YvC x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc u x Eq U)Gap).
- split.
+exact(Yi24 x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi24 x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End QcQY.
Module QcQZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qbc7 Qb3 Qbzs Qbzt QZ Qao QfC QaG QQ QtH Qcn QcQ6 QcQ7 QcQ8 QcQ2 QcQ5 QCf Qma QN Qa3 Qbc6 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Lemma YiJP(x s t:S)ev rec rest r hp:mapped s ->YH ev ->Ya7 s ev rec ->Yn s hp ->w2n hp<=scratchStart ->Yi5 s ev ->YG2 s ev rec ->YcF s ev rec ->YiIY x s rest -> (forall p q,List.In(p,q)rest ->forall b len,YeO x p b len ->w2n b+len<=scratchStart) ->evaluate(YJR,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUz x s t ev rest/\forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY9 s t r ev empty(proj1 M)Act Emp Run Flow M)as(u&z&Mu&G&Du&Bu&Clear&Push&End).
assert(Slots:forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yl u ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J;apply YfRj;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:Ya7 u ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:Yi5 u ev)by(unfold Yi5,Ybn in*;rewrite !Slots by tauto;exact Fit).
assert(Lu:YG2 u ev rec)by(refine(YhL1 s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(YiIP s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(YiIS ev rec a i Fr A);cbn in I;lia. }
pose proof(YiIV x s u ev rec rest hp Fr Full Ptr Hi Old(YiIR s u ev rec Pre))as Span.
destruct(YiIX x s u z[Var Local(strlit "av")]ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)as(Heap& (D&Grow&W&Park) &Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold YUz;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z), (f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(Yfc s z t);[apply(Yfc s u z)|].
+exact(proj2(proj2(proj2 Pre))_ _ _ _ _).
+apply Pass.
+exact(Ya4 z t _ _ _ _ _ End).
Qed.
End QcQZ.
Module QcQa.
Import Qaa QZ.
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
Import Qb3 QJD Qbzx QbbU QBm QU QC5 QXw Qyh Qmo Qao QfC QqO QUD QQ QzF QtH QcQZ QcQ9 QcQ8 QcQ2 QeC Qma QN Qat QbAC Qbc6 Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJQ(s c:T)child ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Y2j s ev rec ->YcF s ev rec ->Ycx s bs tx msg fence first[(ev,rec)] ->Ykq s bs tx msg fence first ev ->evaluate(Ydm,s)=(None,c) ->Yl c msg 32=Yl s msg 32/\Y2j c ev rec/\YcF c ev rec/\ exists hp stop,Yn s hp/\Yn c stop/\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(YB5 s _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
destruct(Yf6W s c h M Ptr Al Limit Run)as(stop&H&_&Span).
change(w2n h<=scratchStart)in Limit.
destruct(Yfz3 s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia)Space)as(Log&Base).
pose proof(YgWA s c child ev rec bs pl rows n bo arr tx log builder msg fence first[(ev,rec)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold Yl;apply W;left;left;left;left;right;right;left.
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(YhLA s c ev rec h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(YiIb s c ev rec Ready(pre_keys Ydm s c None(proj1 M)ltac:(cbn;tauto)Run)_ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.
Lemma YiJR(s t:T)p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Y2j s ev rec ->YcF s ev rec ->Ycx s bs tx msg fence first((ev,rec)::rest) ->Ykq s bs tx msg fence first ev -> (p=YlU \/p=YAx) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t msg 32=Yl s msg 32/\YiIA s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full(owns&R&Seg)Space Which Run Flow.
assert(Arms:exists tail,p=Seq Ydm tail/\(tail=YuW \/tail=YJR)).
{ destruct Which as[->| ->];[exists YuW|exists YJR];split;auto;reflexivity. }
destruct Arms as(tail& -> &Cases).
destruct(Yqv Ydm tail _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
assert(Chain:Ycx s bs tx msg fence first[(ev,rec)]).
{ exists owns;split;[exact R|];intros p q[Eq|[]];apply(Seg p q);now left. }
destruct(YiJQ s c child ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Gap Ch I Ready Full Chain Space Merge)as(Target& (St&Fit&Log&Zero) &Fc&hp&top&Ptr&H&Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,YeO s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h&_&_&_&Hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:YiIY s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold YC in A.
exists top;split;[exact H|change(w2n Yy)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,YeO s p b len ->w2n b+len<=scratchStart)by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(YI _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\YUz s c t ev rest/\forall bs tx msg fence first,Ycb c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(YiIZ s c t YuW ev rec rest r top(or_intror eq_refl)Mc Fr Low Room St H(proj2 Span)Zero Fit Log Fc Old Roof Tail Flow).
- exact(YiJP s c t ev rec rest r top Mc Fr St H(proj2 Span)Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap&End&Pass).
split.
{ pose proof R as(h&_&_&_&P&_&_&_&_&_&MF&FH&_).
unfold Yn in P;rewrite Ptr in P;injection P as<-.
rewrite<-Target;unfold Yl;apply Heap;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _(conj End(conj _(Pass _ _ _ _ _)))))))).
- unfold YUz;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End QcQa.
Module QcQb.
Import SiteTracker.
Import Qck.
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
Import asm.
Import panLang.
Import QZ QU QPW QjD Qcu QsL Qcl Qc5 Qsy QP8 QJ Qab Qbu QN.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Local Opaque Yi.
Lemma YiJS {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->exists x u,eval s e=Some x/\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yj t=Yj u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
  Theorem YiJT {F} (s t:state 64 F)child rec parent previous msg result:code s=Yi -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjk s rec parent previous(n2w 2)msg ->evaluate(finish_body,s)=(Some result,t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->exists en mid,lreach finish_body s YcE en/\ Yj en=Yj s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")msg/\ evaluate(YcE,en)=(None,mid) /\ Yl mid rec 8=panSem.Word previous/\ exists u last,reached finish_body s Yeo u/\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")msg/\ Yj u=Yj(YfO mid parent previous) /\ evaluate(Yeo,u)=(Some result,last) /\ Yj last=Yj t/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56).
Proof.
intros Code Flow Rec Child(Parent&Prev&Kind&Msg)E Out.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
pose proof(SiteTracker.lr0 finish_body s)as Path.
destruct(YiJS _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YiJS _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YiJS _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YiJS _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybt s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybt s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybt s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybt s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YiJS _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Site:lreach finish_body s YcE entry)by(exact(lrs _ _ _ _ _ _ Path(l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with YcE in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(YcE,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v& ->)|(v& ->)].
- exact(YbMd _ creation_prefix_returns _ _ _ Pre).
- exact(Yf1c entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).
pose proof(reached_child _ _ _ _ _ _(Yaa _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymy(strlit "rec")YcE eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymy(strlit "parent")YcE eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbO0 _ _ _ rest mid _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbO0 _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>pose proof(proj2(Yb6i ds last _(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Code)Dispatch))as G;assert(DoneFrame:Yj t=Yj last)by congruence;pose proof(f_equal(@globals 64 _)DoneFrame:globals t=globals last)as DoneG;rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>exact(YmF _ _ _ _(QU.Ybg ps _ _(n2w 8)Rm)Read)end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold Ya;cbn[set_kvar set_global set_globals locals];lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ymy key YcE eq_refl _ _ _ Pre I)end;unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcQb.
Module QcQc.
Import SiteTracker.
Import Qbu QbRf.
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
Import extra.
Import alist.
Import QcQb QZ QU QSA QjD Qcu QsL Qc5 QaG QQ QP8 Qac QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJU {F}(en s:state 64 F)child rec parent prev(kind:word 64)message:= (kind<>n2w 2/\Yj s=Yj(YfO en parent prev) /\ Ya s(strlit "out_start")(Y8(memory en)rec 72) /\ Ya s(strlit "out_size")(Y8(memory en)rec 80)) \/ (kind=n2w 2/\exists sn mid,lreach Qcu.finish_body en YcE sn/\Yj sn=Yj en/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcE,sn)=(None,mid) /\Yl mid rec 8=panSem.Word prev/\ Yj s=Yj(YfO mid parent prev)).
Lemma YiJV(x s:S)parent prev empty:Yj s=Yj(YfO x parent prev) ->FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(YfO x parent prev)).
cbn[YfO set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.
Lemma YiJW(en z:S)child rec parent prev kind message result empty:mapped en ->YF en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjk en rec parent prev kind message -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->exists s last,reached Qcu.finish_body en Yeo s/\ YF s parent/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\ Ya s(strlit "child")child/\Ya s(strlit "kind")kind/\Ya s(strlit "msg")message/\ FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\ YiJU en s child rec parent prev kind message/\ evaluate(Yeo,s)=(Some result,last) /\Yj last=Yj z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YiJT en z child rec parent prev message result(proj1 M)Flow R A Link Run Keep)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Slot&s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+apply(YiJV mid s parent prev empty Frame).
rewrite(Ydyr sn mid None(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path)))Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Z en z child rec parent prev kind message result OK R A Link NC Run)as(s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_&_&_&_&Off&Size&_).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj(YiJV en s parent prev empty Frame Empty)(conj(or_introl(conj NC(conj Frame(conj Off Size))))(conj Call End))))))))).
Qed.
End QcQc.
Module QcQd.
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
Import Qlz Qb3 QbgZ QIr QZ QG3 QP8 QwD Qab QcQ2 QaS Qma QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiJX(en x v:T)child parent prev rest bs tx msg fence first:Yj x=Yj(YfO en parent prev) ->YiIA x v child parent prev rest bs tx msg fence first ->YiIA en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,YaK low(globals en) ->YaK low(globals x)).
{ intros low(h&Ptr&Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(YfO en parent prev)).
cbn[YfO set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,Yfm x t bs tx msg fence first ->Yfm en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(Ya4 _ _ bs tx msg fence first Frame).
exact(proj1(Ygjs en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,YeO en p b len ->YeO x p b len).
{ unfold YeO,Yl;now rewrite Mem. }
assert(Span:forall u,YUz x x u parent rest ->YUz en en u parent rest).
{ intros u(D&Grow&Words&Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite<-Mem;apply Words.
unfold Yev,Yy3,YSu,Yl;now rewrite Mem.
- intros p r I b len L q Q;rewrite<-Mem;exact(Park p r I b len(Rel p b len L)q Q). }
destruct Paths as[(H&R)|(u&z&pl&rows&n&bo&arr&log&builder&M&C&Idx&Run&H& (D&G&W&P) &R&Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _(conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len(Rel p b len L))))).
Qed.
End QcQd.
Module QcQe.
Import QcQX QcQY QcQB Qa3 Qbzs Qbzt.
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
Import extra.
Import alist.
Import Qh8 Qb0 QZ QU QXw Qao QfC QaG QQ QP8 QzF QuO Qab QcQ9 QcQW QcQ3 QcQa QcQA QcQ2 QcQc QcQd QCf QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiJY {F}(en x:state 64 F) (kind:word 64) (p:prog 64)child parent prev(rest:list(word 64*word 64))bs tx msg fence first:=kind=n2w 2 ->exists mid,Yj x=Yj(YfO mid parent prev) /\ Yl mid msg 32=Yl en msg 32/\ deposit_effect en mid child parent prev rest bs tx msg fence first/\ ((p=Ykj/\YqK mid child/\Ybh mid child msg) \/ ((p=YlU \/p=YAx) /\YiJN x bs tx msg fence first)).
Lemma YiJZ(en s x v:S)child rec parent prev rest bs tx msg fence first kind message empty p o:mapped x ->YH child ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->YiJU en s child rec parent prev kind message ->Yj x=Yj s ->Ya x(strlit "child")child ->YiJJ en parent ->YiJI en child parent -> (p=Ykj \/p=YlU \/p=YAx) ->evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Yi5 en parent ->YG2 en parent prev ->YcF en parent prev ->Y8G en parent prev rest bs tx msg fence first ->YiIg en bs tx msg fence first ->Ybh en child msg -> (forall u:S,Yj u=Yj(YfO en parent prev) ->YiJN u bs tx msg fence first) ->YiJY en x kind p child parent prev rest bs tx msg fence first ->Yl v msg 32=Yl en msg 32/\YiIA en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,Yj x=Yj(YfO mid parent prev) /\ Yl mid msg 32=Yl en msg 32/\ deposit_effect en mid child parent prev rest bs tx msg fence first/\ ((p=Ykj/\YqK mid child/\Ybh mid child msg) \/ ((p=YlU \/p=YAx) /\YiJN x bs tx msg fence first))).
{ destruct Switch as[(_&A&_)|(K&_)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x(eq_trans Eq A)))]. }
destruct Middle as(mid&Sw&Target&Effect&Arms).
destruct(YiJM en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw Out Fit0 Log0 Resources Roots)as(Fit&Log&Full&Pl&Zero& (Chain&Space) &Owned).
assert(Ready:Y2j x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YF in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YF;now rewrite G. }
assert(Body:Yl v msg 32=Yl x msg 32/\YiIA x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad&R&L)|(Good&Success)].
- pose proof(Yox mid x child msg(f_equal memory Sw)L)as Links.
pose proof(YfsM mid x child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_& (hp&_&_&_&Ptr&_&Hi&_) &_).
subst p;exact(YiIf x v child parent prev rest o hp bs tx msg fence first M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl&rows&n&bo&arr&log&builder&H).
exact(YiJR x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first M Fr Gap Ch(conj(proj1 Ready)H)Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final&Body).
split;[rewrite Final,<-Target;unfold Yl;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(YiIF en mid v child parent prev rest bs tx msg fence first(proj1(proj2 Effect)) (YiJX mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End QcQe.
Module QcQf.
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
Import extra.
Import alist.
Import Qa2 Qyh Qaa Qao Qb9 QbA QaG QQ QJ QcQ5 Qpz QN QSd Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ytj)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiJa(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->evaluate(YjE,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
refine(YiIP s t ev rec Dom Be _ _).
- intros k I;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ I)s t _(proj1 M)Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.
Lemma YiJb(s t:S)ev rec:mapped s ->w2n rec+104<=w2n ev ->YxU s scratchStart(w2n rec) ->evaluate(Ytj,s)=(None,t) ->YH ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(YiIP s t ev rec Dom Be _ _).
- intros k I;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)s t _(proj1 M)Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(Yde9 s t scratchStart(w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcQf.
Module QcQg.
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
Import extra.
Import alist.
Import Qbx7 QZ QBm Qag QU QXw Qck Qcu QsL Qyh Qmo Qao QaG QK6 QQ QzF QuO QJ Qab QcQ4 QcQf QcQ5 QN QBx QSd QcG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiJc(en s last:S)result parent prev kind child empty:mapped s ->YF s parent ->Ya s(strlit "kind")kind ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcu.finish_body en Yeo s ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) -> (kind<>n2w 2 ->forall p v,(p=Ykj \/p=YlU) ->evaluate(p,s)=(None,v) ->YxU v scratchStart(w2n prev)) ->exists p x v o,Yj x=Yj s/\Ya x(strlit "child")child/\ ((kind=n2w 2/\((Yl s child 160<>panSem.Word(n2w 0) /\p=Ykj) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YAx))) \/ (kind<>n2w 2/\x=s/\(p=Ykj \/p=YlU))) /\ reached Qcu.finish_body en p x/\evaluate(p,x)=(o,v) /\ (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> &Release&_)|(_& -> &_)].
- assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YiJa t last parent prev _(YI _ _ _ _ Prefix M)Fr Ev Release).
- exact(YiIN last last parent prev Fr Low Gap(YiIK last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YhGV Qcu.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(YiIO v t last parent prev(YiIN v t parent prev Fr Low Gap(YiIK v t parent prev Frame))Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxU _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Ykj \/p=YlU) /\reached Qcu.finish_body en p s/\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Ykj;split;[now left|];split;assumption.
- exists YlU;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Site&Arm).
exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Site&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yno Ytj ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj(or_introl eq_refl)_)))))).
exact(YiIO u t last parent prev(YiJb u t parent prev(YI _ _ _ _ Pick M)Gap(Range p u Which Arm)Run Fr)Tail).
Qed.
End QcQg.
Module QcQh.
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
Import extra.
Import alist.
Import Qui QcI QZ Qag QU Qck Qaa Qao QbN QaG Qsy QaP QQ QP8 QzF QuO Qab Qbu Q4N QN QSd Qa3 QdS QJ3 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example arms_keep_ev:keeps_key(strlit "ev")Ynj Ykj=true/\keeps_key(strlit "ev")Ynj YlU=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YiJd {F}(en:state 64 F)parent prev rec:=buffer_below_rec en parent prev/\ (Y8(memory en)rec 80=n2w 0 \/w2n(Y8(memory en)rec 72)+w2n(Y8(memory en)rec 80)<=w2n(Y8(memory en)parent 32)).
Lemma YiJe {F}(start x en:state 64 F)child rec parent prev rest:YbZ start x ->YaH x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->YH parent ->YkR x en ->YiJd en parent prev rec.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&_&_&upper&Ptr&Buffers) (A&B&Ch) (_&_&Window)Low Fr(High&_).
pose proof(proj1 Ex)as(E&R&_).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(YfzD _ _ _ _ _ _ _ Buffers)as(Lo&Size&Fit&Top&_).
destruct Ex as((_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&_&P&_&Le&End) &_).
rewrite P in Ptr;injection Ptr as<-.
inversion Nested as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Fr as(Floor&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct Fc as(_&ChildEnd&_);change scratchEnd with 2965299200 in ChildEnd.
change(w2n Yy)with scratchStart in High.
assert(Keep:forall p i,(p=parent \/p=rec) ->i<=80 ->Y8(memory en)p i=Y8(memory x)p i).
{ intros p i H I;unfold Y8;rewrite High;[reflexivity|].
destruct H as[->| ->];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YiJd,buffer_below_rec;rewrite !Keep by(auto||lia);split;[lia|exact Window].
Qed.
Lemma YiJf {F}(en s v:state 64 F)parent prev rec p:mapped s ->YH parent ->YF s parent ->YiJd en parent prev rec ->Yj s=Yj(YfO en parent prev) ->Ya s(strlit "out_start")(Y8(memory en)rec 72) ->Ya s(strlit "out_size")(Y8(memory en)rec 80) -> (p=Ykj \/p=YlU) ->evaluate(p,s)=(None,v) -> (forall i,YnG i ->Yl v parent i=Yl s parent i) ->YxU v scratchStart(w2n prev).
Proof.
intros M Fr Act(Below&Window)Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Eq).
assert(Fields:forall i,YnG i ->Yl v parent i=Yl en parent i)by(intros i I;rewrite(Bv i I);unfold Yl;now rewrite Mem).
pose proof(YI _ _ _ _ Arm M)as Mv.
assert(Ev:YF v parent).
{ unfold YF in*;rewrite<-Act.
destruct Which as[->| ->];[exact(Yap _ _(proj1 active_writer_table)(Ykj,s)(proj1 M)(proj1 arms_keep_ev)None v Arm) |exact(Yap _ _(proj1 active_writer_table)(YlU,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(Ymy key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(YfSI v parent prev(Y8(memory en)rec 80) (Y8(memory en)rec 72)Mv Fr Ev(YfSG en v parent prev Fields Below)).
+unfold Ya;rewrite Words by auto;exact Size.
+unfold Ya;rewrite Words by auto;exact Off.
+destruct Window as[Z|Fit];[now left|right;right].
unfold Y8;unfold Yl in Fields;rewrite Fields by(unfold YnG;auto);exact Fit.
Qed.
End QcQh.
Module QcQi.
Import SiteTracker.
Import QcQQ QcQT Qma Qat Qlz Qco QcQX Qh8 QjD QcQY Qb0 QP8 QcQB QCf Qbzs QfC QcQe.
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
Import extra.
Import alist.
Import Qvy QZ QU QXw Qcu QsL Qc5 Qao QbN QQ QzF QuO Qac QJ Qab QcQ4 QcQg QcQW QcQh QcQ2 QcQc QcQ5 QN QSd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJg {F}(en z:state 64 F)child rec parent prev rest bs tx msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->YaH en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjk en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->Yl mid rec 8=panSem.Word prev ->Yl mid msg 32=Yl en msg 32/\ (YiJ9 en mid child/\ Yfm en mid bs tx msg fence first/\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO en p b len ->forall a,YC b len a ->memory mid a=memory en a)) /\ (Yl mid child 160<>panSem.Word(n2w 0) ->Ybh mid child msg) /\ (Yl mid child 160=panSem.Word(n2w 0) ->Yaw mid).
Lemma YiJh(en z:S)child rec parent prev rest bs tx msg fence first result empty:mapped en ->YaH en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->YH child ->w2n child+280<=w2n parent ->YiJJ en parent ->YiJI en child parent ->Yi5 en parent ->YG2 en parent prev ->YcF en parent prev ->Y8G en parent prev rest bs tx msg fence first ->YiIg en bs tx msg fence first ->Ybh en child msg -> (forall u:S,Yj u=Yj(YfO en parent prev) ->YiJN u bs tx msg fence first) -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcF en p r) -> (forall mid:S,Yfm en mid bs tx msg fence first ->Yaw mid ->forall u:S,Yj u=Yj(YfO mid parent prev) ->YiJN u bs tx msg fence first) -> (forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->evaluate(YcE,sn)=(None,mid) ->YqK mid child) ->YiJd en parent prev rec ->YiJg en z child rec parent prev rest bs tx msg fence first ->exists v,(Yl v msg 32=Yl en msg 32/\YiIA en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
pose proof Chain as(A&R&Sp).
assert(Link:exists kind message,Yjk en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct(YiJW en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)as(s&last&At&Ev&Cur&Ch&K&Msg&E&Switch&Call&End).
assert(Window:kind<>n2w 2 ->forall p v,(p=Ykj \/p=YlU) ->evaluate(p,s)=(None,v) ->YxU v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_&Eq&Off&Size)|(Bad&_)];[|contradiction].
exact(YiJf en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size Which Done(YiJL en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YiJc en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)Ev K Ch E At Fr Low Gap Flow Call Window)as(p&x&v&o&Eq&C&CaseP&Path&Body&Out&Tail).
assert(Which:p=Ykj \/p=YlU \/p=YAx)by tauto.
exists v;split.
{ exact(YiJZ en s x v child rec parent prev rest bs tx msg fence first kind message empty p o(path_mapped _ _ _ _ M Path)Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0 ltac:(intro Two;subst kind;destruct Switch as[(Ne&_)|(_&sn&mid&Path0&F&K0&Ch0&Msg0&Pre&Saved&Sw)]; [exact(False_rect _(Ne eq_refl))|];destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)as(Target& (High&Pass&Park) &Fail&Success);destruct(YiJF en sn mid M F Pre)as(Dom&Grow);pose proof(conj High(YiJB en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];assert(E160:Yl s child 160=Yl mid child 160)by(unfold Yl;now rewrite(f_equal memory Sw:memory s=memory mid));destruct CaseP as[(_& [(NZ&Bad)|(Zero&Good)])|(Ne&_)]; [left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite<-E160]] |right;split;[now right|apply(Lookup mid Pass);[apply Success;now rewrite<-E160|exact(eq_trans Eq Sw)]] |exact(False_rect _(Ne eq_refl))])). }
exact(YiIO v last z parent prev Tail(YiIN last z parent prev Fr Low Gap(YiIK last z parent prev(eq_sym End)))).
Qed.
End QcQi.
Module QcQj.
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
Import Qbgf Q5m Q63 Qb0 QZ Qaa Qao QFe Qnl QaQ QN Qat Qae Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJi(s t:T)child bs tx msg fence first owns:YH child ->YOV s t child ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\ (forall b len,owns b len ->forall a,YC b len a ->memory t a=memory s a) /\ (Yaw s ->Yaw t) /\ (Ybh s child msg ->Ybh t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G&D&B&Outside).
pose proof(YgkN _ _ _ Fc Change)as W.
pose proof R as(h&_&_&_&H&Al&Max&_&_&_&Msg&Top&_&_&_&_&_&_&_&Fit).
split;[exact(Yje s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G)W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a(_&End);destruct(Fit _ _ O)as(_&_&Bound);apply W;lia.
- split.
+refine(YuA s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+assert(Safe:YgkT s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(Ygkd s t child child Safe Fc(or_introl eq_refl)msg _).
intros i I;unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcQj.
Module QcQk.
Import Qb99 Qb0 Qam QZ QcKD QaG.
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
Import QfJ Qb4k Qb97 Qb3 Qui Qas QdE QU Qdv QU0 Qaz6 QAJ Qao QbN Qng QQ QC0 Qab Qb98 Qlq QcQ3 QcQ2 Qma QjN QN Qae Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJj(e last:T):witer journal_guard journal_body e last ->last=e \/exists snap count,Ya e(strlit "snap")snap/\ FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(Yaps e v Guard Nonzero)|exact Done].
Qed.
Theorem YiJk(start x mid ep en:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YaH x child rec((parent,prev)::rest) ->Yvm start x ->Ys2 x bs tx msg fence first ->YH parent ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)rest ->YH p) ->Yaw x ->YbX bs tx log bo arr floor ->Yj mid=Yj x ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep -> (forall snap count,Yl x child 160<>panSem.Word(n2w 0) ->Yl x rec 24=panSem.Word snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO x p b len ->YGK x tx log b len)) ->Yl en msg 32=Yl x msg 32/\Yaw en/\ Ycb x en bs tx msg fence first/\ (YH child ->Ybh x child msg ->Ybh en child msg) /\ YkR x en/\ pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:Yj en=Yj x ->Yl en msg 32=Yl x msg 32/\Yaw en/\ Ycb x en bs tx msg fence first/\ (YH child ->Ybh x child msg ->Ybh en child msg) /\ YkR x en/\ pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold Yl;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(Ycc x en Eq Links)|].
split;[exact(Ya4 x en _ _ _ _ _ Eq)|].
split;[intros _;exact(Yox x en child msg(f_equal memory Eq))|].
split;[exact(Ynr x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiIG x en parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older(Ynr x en Eq)(Ya4 x en _ _ _ _ _ Eq)_).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
destruct(classical_dec(Yl x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:YF mid child)by(unfold YF;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:Yl mid child 160=panSem.Word(n2w 0))by(unfold Yl;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(Yi0W mid ep child(proj1 Mm)Act Flag Call);exact Mid. }
destruct(YeYE mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:Yj e=Yj x)by(now rewrite Fe,Mid).
assert(Ye:Yj en=Yj last)by(now rewrite End,Fl).
destruct(YiJj e last W)as[Eq|(snap&count&S&N&Lt)].
+apply Frame;now rewrite Ye,Eq,Xe.
+unfold Ya in Snap,S;rewrite Snap in S;injection S as<-.
change(eval mid YeY3=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(YmF _ _ _ _(YdJ mid _ rec 24 Cur)Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
destruct(YMT e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Xe Links)Bounds(YeY8 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)W)as(_&LastLinks&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yl a msg 32)Xe:Yl e msg 32=Yl x msg 32).
rewrite(f_equal(fun a=>Yl a msg 32)Ye:Yl en msg 32=Yl last msg 32).
exact(Yf2A e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(YeY8 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)Groups 32 ltac:(lia)). }
split;[exact(Ycc last en Ye LastLinks)|].
split;[exact(Yfc x e en _ _ _ _ _(Ya4 x e _ _ _ _ _ Xe) (Yfc e last en _ _ _ _ _ Move(Ya4 last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(Yox last en child msg(f_equal memory Ye)).
exact(Yf2B e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child(YeY8 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)High Groups Fc(Yox x e child msg(f_equal memory Xe)L)). }
split;[exact(YpB x e en(Ynr x e Xe)(YpB e last en High(Ynr last en Ye)))|].
refine(YiIH start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older(YpB x e en(Ynr x e Xe)(YpB e last en High(Ynr last en Ye))) (Yfc x e en _ _ _ _ _(Ya4 x e _ _ _ _ _ Xe) (Yfc e last en _ _ _ _ _ Move(Ya4 last en _ _ _ _ _ Ye)))_ _).
*apply(Yerh x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,Yn e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold Yn in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound(Qb4k.Yere x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
*intros p r Old b len Part.
destruct Live as(rn&prior&L&R).
destruct Own as(owns&Rt&Seg).
exact(Yf25 x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False) (ex_intro _ rn(ex_intro _ L R))Rt(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)) (Sep p r Old b len Part) (fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End QcQk.
Module QcQl.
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
Import QfJ QbXI Qb4k Qb97 Qb3 Qui Qbzi Qas Qb0 QZ QU Qdv QjD QAJ QzJ Qao Qng QQ Qab Qb98 QcQk Qb99 QeC Qma QjN QN Qae Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QaQ Qat.
Lemma YiJl(origin x e last y:T)bs pl rows n bo arr tx log buf address msg fence first(frames:list(word 64*word 64)):Yj e=Yj x ->Yj y=Yj last ->YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first -> (exists owns,Y7 x bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->owns b len) ->YJW e last log -> (forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->YGK x tx log b len) ->forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->forall q,YC b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live(owns&R&Seg)Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(YerP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof(Yf25 x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)L R O(Sep p r I b len Part) (fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len O)as(Base&Size&Roof).
assert(Bound:forall hp,Yn e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yn in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as<-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound(Qb4k.Yere x e _ _ _ _ Xe G))q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.
Lemma YiJm(origin x y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yaw x ->YbX bs tx log bo arr floor ->Ybh x child msg -> (exists owns,Y7 x bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->owns b len) -> (exists e last,Yj e=Yj x/\witer journal_guard journal_body e last/\Yj y=Yj last) -> (forall e last snap count,Yj e=Yj x ->witer journal_guard journal_body e last ->Yj y=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->YGK x tx log b len) ->Yl y msg 32=Yl x msg 32/\YkR x y/\Ycb x y bs tx msg fence first/\ Ybh y child msg/\(forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->forall q,YC b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res(e&last&Xe&W&Ye)Seed.
destruct(YiJj e last W)as[Same|(snap&count&S&N&Lt)].
- assert(F:Yj y=Yj x)by(now rewrite Ye,Same,Xe).
split;[unfold Yl;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(Ynr x y F)(conj(Ya4 x y _ _ _ _ _ F) (conj(Yox x y child msg(f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
pose proof(YeY8 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YMT e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Xe Links)Bounds Le W)as(_&_&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yl a msg 32)Xe:Yl e msg 32=Yl x msg 32).
rewrite(f_equal(fun a=>Yl a msg 32)Ye:Yl y msg 32=Yl last msg 32).
exact(Yf2A e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(YpB x e y(Ynr x e Xe)(YpB e last y High(Ynr last y Ye)))|].
split;[exact(Yfc x e y _ _ _ _ _(Ya4 x e _ _ _ _ _ Xe) (Yfc e last y _ _ _ _ _ Move(Ya4 last y _ _ _ _ _ Ye)))|].
split.
+apply(Yox last y child msg(f_equal memory Ye)).
exact(Yf2B e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child Le High Groups Fc(Yox x e child msg(f_equal memory Xe)Ch)).
+exact(YiJl origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.
Lemma YiJn(x sn y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yaw x ->YbX bs tx log bo arr floor ->Ybh x child msg ->Ycx x bs tx msg fence first frames ->Yj sn=Yj x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yl x child 160<>panSem.Word(n2w 0) ->evaluate(YcE,sn)=(None,y) -> (forall e last snap count,Yj e=Yj x ->witer journal_guard journal_body e last ->Yj y=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeO x p b len ->YGK x tx log b len) ->Yl y msg 32=Yl x msg 32/\YkR x y/\Ycb x y bs tx msg fence first/\ Ybh y child msg/\(forall p r,List.In(p,r)frames ->YhKf x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
assert(Err:Yl sn child 160<>panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgN4 sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns&R&Seg).
exact(YiJm x x y child bs pl rows n bo arr tx log buf msg fence first floor frames M Fc Links Bounds Ch(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye))))Seed).
Qed.
End QcQl.
Module QcQm.
Import Qad Qaa Qbgf.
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
Import extra.
Import alist.
Import Qbgf Q34 Qb97 Q5m Q63 Qb3 Qbzi Qas Qb0 QZ QT QU QPW Qdv Q7N QDP QW4 QAJ Qao QaG Qsy Qng QQ Qab QcQQ QcQj QcQl QeC Qma QjN QN Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiJo(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yaw s ->YbX bs tx log bo arr floor ->Ybh s child msg ->Ycx s bs tx msg fence first frames ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last -> (forall u,evaluate(Y1w,h)=(None,u) ->evaluate(YgkL,u)=(None,last) ->forall e w snap count,Yj e=Yj h ->witer journal_guard journal_body e w ->Yj u=Yj w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeO s p b len ->YGK h tx log b len) ->Yl t msg 32=Yl s msg 32/\YiJ9 s t child/\Ycb s t bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->YhKf s t p) /\ Yl t child 160<>panSem.Word(n2w 0) /\Ybh t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch(owns&R&Seg)Pre Run Caught Err Handler End Seed.
destruct(YgkO s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJi s h child bs tx msg fence first owns Fr Fee R)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM7 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YiJm s h u child bs pl rows n bo arr tx log buf msg fence first floor frames Mh Fr(Lh Links)Bounds(Chh Ch) (ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (YgkP h u Mh Restore)(Seed u Restore Tail))as(Target&High&Move&Child&Park).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1w eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkM u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOV u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
destruct(YiJi u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_&Final&_&Ct).
split.
{ pose proof R as(hp&_&_&_&_&_&Lim&_&_&_&Room&Top&_).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by(rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Lim;lia).
unfold Yl in Target|-*;now rewrite(YgkN _ _ _ Fr Change _ Below),Target,(YgkN _ _ _ Fr Fee _ Below). }
split.
- destruct(YgkV s h u t child Fee High Change)as(H&K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply YMZ;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+intros O Q;exact(proj1(YiJi u t child bs tx msg fence first O Fr Change(Move O(proj1(YiJi s h child bs tx msg fence first O Fr Fee Q))))).
+split.
*intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
*split;[|exact(Ct Child)].
unfold Yl;rewrite(f_equal memory End:memory t=memory last);unfold Yl in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End QcQm.
Module QcQn.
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
Import Qbgf Qb97 QZ Qdv QAJ Qaa Qao QoL Qnl QN Qau Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJp(x y:T)child bs pl rows n bo arr tx log address builder msg fence first floor:YH child ->YOV x y child ->YbX bs tx log bo arr floor ->YsU x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YsU y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first/\ forall b len,YGK x tx log b len ->YGK y tx log b len.
Proof.
intros Fr C(Before&After&Bo&Arr&_)Live.
pose proof C as(G&D&B&_).
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(YgkN _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YeYB x y h h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Live _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)Before ltac:(lia)).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yn in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeY9 x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Seg(Lo&Hi);symmetry;apply Keep;pose proof(YQ5 y h r c k Ready Seg);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yl in S|-*;rewrite Keep;[exact S|].
rewrite Yo by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QcQn.
Module QcQo.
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
Import extra.
Import alist.
Import Qlz Qb97 Qas Qb0 QZ QU Qdv QjD Qcu QAJ Qc5 Qao QbN Qng QQ QtH Qab QcQi QcQQ QcQl QeC Qma QjN QN Qat SiteTracker Qco Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJq {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->YaH en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjk en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->Yl mid rec 8=panSem.Word prev -> (Yl en child 160=panSem.Word(n2w 0) ->Yl mid msg 32=Yl en msg 32/\ (YiJ9 en mid child/\ Yfm en mid bs tx msg fence first/\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO en p b len ->forall a,YC b len a ->memory mid a=memory en a)) /\ (Yl mid child 160<>panSem.Word(n2w 0) ->Ybh mid child msg) /\ (Yl mid child 160=panSem.Word(n2w 0) ->Yaw mid)) /\ (Yl en child 160<>panSem.Word(n2w 0) -> (forall e last snap count,Yj e=Yj en ->witer journal_guard journal_body e last ->Yj mid=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO en p b len ->YGK en tx log b len)).
Lemma YiJr(en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped en ->YH child ->Yaw en ->YbX bs tx log bo arr floor ->Ybh en child msg ->Ycx en bs tx msg fence first((parent,prev)::rest) ->YiJq en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJg en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
destruct(classical_dec(Yl en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(YiJn en sn mid child bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc Links Bounds Ch Res Eq K C NZ Pre(Fail NZ))as(Target& (High&Keys&_) &Move&Child&Park).
split;[exact Target|].
split.
- split.
+split.
*intros a A;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia.
*intros k I;apply Keys;cbn in I|-*;tauto.
+split;[intros O R;exists O;split;[exact(Move O R)|intros;assumption]|exact Park].
- split;[intros _;exact Child|].
intro Z;exfalso;apply NZ;rewrite<-Z;unfold Yl;symmetry;apply High.
change(w2n Yy)with scratchStart;rewrite frame_offset by(first[exact Fc|lia]);pose proof(proj1 Fc);lia.
Qed.
End QcQo.
Module QcQp.
Import Qjw QsZ QsV Qay.
Import SourceSemantics Parameters.
Import QcQS QG Qan QaK.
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
Import extra.
Import alist.
Import Qbgf Qbgg Qbgh Q34 Qb97 Qas Qb0 QZ QT QU QPW Qdv QDP QjD Qcu QAJ Qc5 Qao QbN Qng QQ QJ Qab QcQi QcQm QcQR QcQn QcQo QeC Qma QjN QN SiteTracker Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJs {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->YaH en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjk en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->Yl mid rec 8=panSem.Word prev -> (Yl en child 160=panSem.Word(n2w 0) -> (forall d done err h last,reached Qcu.finish_body en(Yh guestFn_create_finish)d ->Ya d(strlit "child")child ->Ya d(strlit "msg")message ->Yj d=Yj en ->evaluate(Yh guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->reached Qcu.finish_body en Yf1b h ->Yj h=Yj done ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj mid=Yj last ->forall u,evaluate(Y1w,h)=(None,u) ->evaluate(YgkL,u)=(None,last) ->forall e w snap count,Yj e=Yj h ->witer journal_guard journal_body e w ->Yj u=Yj w ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO en p b len ->YGK en tx log b len)) /\ (Yl en child 160<>panSem.Word(n2w 0) -> (forall e last snap count,Yj e=Yj en ->witer journal_guard journal_body e last ->Yj mid=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO en p b len ->YGK en tx log b len)).
Lemma YiJt(start en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcu.finish_body en -> (exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yam en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YiJ3 start(clock z) ->YiIz start ->w2n(YD bs)+59<=w2n tx ->YbF en log ->mapped en ->YH child ->Yaw en ->YbX bs tx log bo arr floor ->Ybh en child msg ->Ycx en bs tx msg fence first((parent,prev)::rest) ->Yi0h bs tx msg fence first en child rec ->YiJs en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJg en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(YiJr en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:Yl sn child 160=panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(YgkX Qcu.finish_body en sn mid child message(Yaa _ _ _ _ Path) (proj1 M)K C Msg Z Pre)as(d&done&At&Kid&Name&Frame&Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv&Body&End)|(err&h&last&Body&Hit&Err&Caught&Handler&End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(YiJD en mid child message bs tx msg fence first((parent,prev)::rest)M(proj1 Chain)Fc Res Links Ret(YiJE start en mid z _ child message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Ms Base Low HitEn Run Get Clear Gap Names(ex_intro _ floor Bounds)Fc Cursor Rt Res(Keys(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))))as(Target&H&Pass&Park&Flag&L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _(NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(YgkO en d done h child err M(proj1 Chain)F Body Caught)as(_&Fee).
assert(Keep:forall u,evaluate(Y1w,h)=(None,u) ->evaluate(YgkL,u)=(None,last) ->forall e w snap count,Yj e=Yj h ->witer journal_guard journal_body e w ->Yj u=Yj w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsU h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeO en p b len ->YGK h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address&Live) &Sep).
destruct(YiJp en h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fc Fee Bounds Live)as(L&Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(YiJo en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc(proj1 Chain)Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)as(Target&H&Pass&Park&NZ&Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _(NZ E))).
Qed.
End QcQp.
Module QcQq.
Import QuR QcP0 Qji QcI.
Import SiteTracker QjD Qh8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei QcI QZ QdE Qgz Qcu QfW QcR Qcp FrameIterationWork Qa4 Qao QaG QaP Qcm QaU QaX Qbq QaR QaH Qb6 Qai QJ Qab QcQW QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiJu {F}(start x y:state 64 F):=forall child rec parent prev,YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yl x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(YeC,YaX(dec_clock x))=(None,mid) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached YR(dec_clock x)Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->clock y<=clock z ->YF en child ->reached QG.entry_call start Qcu.finish_body en/\YiJI en child parent/\ forall sn post,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->evaluate(YcE,sn)=(None,post) ->YqK post child.
Lemma YiJv input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<=clock y ->YbZ start x ->YbH(dec_clock x)y j ->YiJu start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached QG.entry_call start Yb9 x)by exact(reached_trans _ _ _ _ _ _ H(Ycl head x Pre)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Hit.
assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(Y0R input ctxt s0 k(cut+1)head x ep en D Layout Late H Pre On Iter Route Edge)as(_&Keys).
destruct Bx as(kid&rec&tail&root&stack&Ex&Rest).
destruct Ex as(_&_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as<-.
unfold YF in Act1,Act;rewrite Act in Act1;injection Act1 as<-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(YiF7 input ctxt s0 k(cut+1)en z result c D r Layout CurEn Rlo ltac:(lia)U P Hit Body(N.le_trans _ _ _ Low Time)Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(YiEz input ctxt s0 k(cut+1)en c D Layout ltac:(lia)Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow(N.le_trans _ _ _ Low Time))). }
Qed.
End QcQq.
Module Q7J.
Import Qji QcQq QsZ QsV.
Import SiteTracker QjD Qh8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei QcI QZ QdE Qgz Qcu QfW QcR Qcp FrameIterationWork Qa4 Qao QfC QbN QaG QaP QaU QaX Qbq QaR QaH QC0 Qai Qcn QJ Qab QnF Qlq QcQW QcQ0 QcQ2 QJR QN QG QJ3 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiJw {F}(start x y:state 64 F)bs tx msg fence first:=forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya7 y parent prev ->Yei x y parent prev ->YcF x parent prev ->Yl y msg 32=Yl x msg 32/\YiIA x y child parent prev rest bs tx msg fence first.
Definition YiJx {F}(x:state 64 F):=forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).
Definition YiJy {F}(start x y:state 64 F):=forall child rec parent prev,YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yl x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(YeC,YaX(dec_clock x))=(None,mid) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached YR(dec_clock x)Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->clock y<=clock z ->YF en child ->reached QG.entry_call start Qcu.finish_body en/\YiJI en child parent/\ forall sn post,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->evaluate(YcE,sn)=(None,post) ->YqK post child.
Definition YiJz(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->YbH(dec_clock x)y j ->Yvm start x ->Ytc x msg ->Ys2 x bs tx msg fence first ->YuD x -> (YiJ3 start(clock y) ->YiIz start ->YiJx x ->YiJy start x y ->YiJw start x y bs tx msg fence first) ->Yl y msg 32=Yl x msg 32/\Yvm start y/\Ytc y msg/\Ys2 y bs tx msg fence first/\YuD y.
Lemma YiK0 input ctxt s0 k cut head bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->cut+1<=clock x ->YZ x) ->YiJz start head(cut+1)bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(YiI8 input ctxt s0 k cut head bs tx msg fence first x y j D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJv input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YiJ4 input ctxt s0 k(cut+1) (clock y)D U P Low) (YiJ0 input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target&Paths).
split;[exact Target|]. destruct Paths as[(Span&Pass)| (u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiIC x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiID x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
Qed.
End Q7J.
Module QcQr.
Import QcQ5.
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
Import Qb3 Qbzx QUP Qao QfC QbN QUD Qlq QcQ2 Qma QN Qat QbAC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiK1(x u z y:T)parent prev rest hp:YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcF u parent prev ->Yn u hp ->w2n hp<=scratchStart -> (forall p r,List.In(p,r)rest ->forall b len,YeO x p b len ->w2n b+len<=scratchStart) ->YUz x u z parent rest ->pop_tail z y parent prev ->YUz x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit(D&G&W&Park)(E&Grow&Heap&_).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _(W q Q)).
destruct(YzP u parent prev hp q(Yfi u parent prev Full)Fr Ptr Q)as[H|H].
+apply Heap;left;lia.
+apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _(Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold YC in Cell;lia.
Qed.
Theorem YiK2(x z y:T)child rec parent prev rest bs tx msg fence first:YaH x child rec((parent,prev)::rest) ->Ys2 x bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcF x parent prev ->pop_tail z y parent prev ->YiIA x z child parent prev rest bs tx msg fence first ->YiIA x y child parent prev rest bs tx msg fence first.
Proof.
intros C(owns&R&Seg)Fr Gap Low Room Before Effect Paths.
destruct R as(hp&_&_&_&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,YeO x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len(Seg child rec _ C p r(or_intror(or_intror Old))b len(or_introl Part)))as(_&_&Roof);lia. }
pose proof Effect as(_&_&_&Pass).
destruct Paths as[(Span&Move)|(u&v&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&First&Last&Move&End)].
- left;split;[exact(YiK1 x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more&Ru&Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru)Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move(Yfc v z y _ _ _ _ _ End(Pass bs tx msg fence first))))))))).
destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Lim&_).
destruct(Yf6W u v h M H Al Lim Call)as(k&P&_&_&Hi).
destruct First as(D&G&W&_).
pose proof(Yop x u parent prev Before D G W)as Full.
pose proof(YhLA u v parent prev h child M Fr Gap(proj1(proj1 I))Ch H Lim Al Full Call)as Returned.
exact(YiK1 x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End QcQr.
Module QcQs.
Import Q5P QU0 Qjw QgL Qaa QsZ QsV Qan QcQp QcQQ QeP QcQY QgR Qay QaC QcQB QJR QkL Quv QcQ3 QCf Qbzs Qbzt Qad QtH Qa3 Qui.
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
Import Qvy QbsG QbxO QcI Qas QZ Qgj Qg3 Qdv Qgz Qe0 Qcu Qih Qcp FrameIterationWork Qa4 Qao QfC QbN QaG QaU Qng QaX QaR QQ Qbz Qb6 Qac QC0 Qcn QJ Qab Qlq QcQi QcQ4 QcQk QcQW QcQh Q7J QcQr QcQ5 QN Qa3 Qsf Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiK3 {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya7 y parent prev ->Yei x y parent prev ->YcF x parent prev ->forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->YTh x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first.
Theorem YiK4(start x y:T)j bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YbF x log ->mapped x ->YbZ start x ->Yvm start x ->Ys2 x bs tx msg fence first ->Ytc x msg ->YmQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->w2n(YD bs)+59<=w2n tx ->Yaw x ->YbX bs tx log bo arr floor ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j ->YoA bs tx msg fence first x ->YiK3 x y bs pl rows n bo arr tx log buf msg fence first ->YiJ3 start(clock y) ->YiIz start ->YiJx x ->YiJy start x y ->YiJw start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:YmD y)by(destruct(Yfe y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg89(dec_clock x)y j(proj1 M)Run Act Step)as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcu.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\ (Yj y=Yj z \/exists h u,Yj h=Yj z/\evaluate(YxM,h)=(None,u) /\Yj y=Yj u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ymd _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaL _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaL _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymd _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiJk start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YF in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y8G en parent prev rest bs tx msg fence first).
{ refine(YiIh x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(RootEn:YiIg en bs tx msg fence first).
{ exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Yop x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfEB start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(YcNo x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yl en parent i=Yl x parent i).
{ intros i I;apply(proj1 High);change(w2n Yy)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:Yi5 en parent).
{ unfold Yi5,Ybn in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YG2 en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhL1 x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(Yh6s start x en child rec _ Bank Chain(YcS _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Mz:mapped z)by exact(YI _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(Su:Ya7 u parent prev)by(change(Ya7(Yj u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhH1 h u parent prev Mh Fr Room Su Catch))). }
assert(Parent:memory x rec=panSem.Word parent/\Yl x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail&E0);injection E0 as<- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent&Previous).
pose proof(proj1(proj1(YaL _ _ _ N)))as Fc.
assert(Finish:Yah(Some result))by(destruct Flow as[(rv& ->)|(exn& ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YiJ3 start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn&Fields&Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
pose proof(YiJK start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YiJe start x en child rec parent prev rest Bank Chain(Saved parent rec B Parent)(YcS _ _ _ Ex)Fr High)as Output.
assert(EntryKey:Yi0h bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(YcS _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaL _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yl en rec i=Yl x rec i).
{ intros i Small;unfold Yl;apply(proj1 High);change(w2n Yy)with scratchStart.
destruct Fc as(_&Roof&_);rewrite Yo by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Yci x en bs tx msg fence first key Move Held))].
unfold Yl;rewrite(proj1 High);[exact Cell|change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->YTh en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi23 x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
destruct(YeYE mid ep(proj1 Mm)Call)as[Same|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
+rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+destruct(YiJj e last W)as[->|(snap&cnt&_&Name0&Lt)].
*assert(Eq0:Yj en=Yj x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
*rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YiJs en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
destruct(YiJh en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn(ChildEn Fc Child0) (fun u=>YiJO en u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RtEn LinksEn Addr) (YiJC x en root stack child rec parent prev rest bs tx msg fence first N ltac:(destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets)High Transfer)ltac:(intros post Pass L u Sw;destruct(Pass(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RtEn)as(more&Ru&Sub);exact(YiJO post u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yey post bs tx msg fence first _ more Ru Sub)L Addr Sw))Restore Output(YiJt start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Ms Base Low HitEn Cursor RtEn GetZ Clear Addr(YmC YR(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths))as(v& (TargetV&Short) &Tail).
assert(Total:pop_tail v y parent prev).
{ refine(YiIO v z y parent prev Tail _).
refine(YiIN z y parent prev Fr ltac:(lia)Room _).
exact(YiIM z y parent prev Mz Fr ltac:(lia)Room St Exit). }
split.
{ rewrite<-TargetEn,<-TargetV;unfold Yl;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h&_&_&_&_&_&Lim&_&_&_&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
refine(YiK2 x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia)Room Before Total(YiIF x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End QcQs.
Module QcQt.
Import Qc10.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QYz Qlz Qc1n Qc1o QbWa Qbvp Qb3 QbwH QcI QZ Qgz Qhw QaF FrameIterationWork QbT QfC QbN QaG QbF0 Qkg QpO QQ Qbz Qkr QwD QC0 QnF Q4y Qma QN Qat Qa3 Qio Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiK5 {F}(s t:state 64 F)ev rec tail:= (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeO s p b len ->forall x,YC b len x ->memory t x=memory s x) /\ (exists l,YDQ t ev rec l/\Yl t ev 88=panSem.Word l).
Lemma YiK6(s:S)frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r]rest IH];[exact(fun _=>Logic.I)|].
intros(_&O&Sep);exact(conj(IH O)Sep).
Qed.
Theorem YiK7(start x u:S)lower root stack ev rec tail pc bs tx msg fence first:let a:=Ybj(YaX(dec_clock x))pc in let y:=Yku(dec_clock x)u pc in mapped x ->YZ x ->evaluate(Yz,a)=(None,u) ->YaH x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ywj start x bs tx msg fence first ->Yfm a u bs tx msg fence first -> (qbb a ev rec u \/YWP start a a u ev rec tail lower) ->YbZ start y ->YuD y -> (forall p,Yev a ev p ->scratchStart<=w2n p ->memory u p=memory a p) -> (~YF u ev ->~YIG u) ->YiK5 x y ev rec tail ->Yvm start y.
Proof.
intros a y M(hp&fp&sp& (Hp&_) &_)Call C N((Bank&X) &Res)Pass Route Next Ord Hot Empty(Heap&Parent).
destruct(X ev rec tail C)as((l&Inv) &Park).
assert(Obs:Yei x y ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
pose proof(Yqt x y ev rec _ _(proj2(proj2 C)) (proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(Move:Yfm x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns(Ya4 x a bs tx msg fence first eq_refl owns R))as(more&T&Sub).
exists more;exact(conj(Ya4 u y bs tx msg fence first eq_refl more T)Sub). }
destruct(YhOL x y root stack ev rec tail l bs tx msg fence first hp(proj1(evaluate_invariants _ _ _ _ Call)) (YhOK a u M Call)N Hp Inv(Res ev rec tail C)Move Heap Park Obs Hot)as((Fp&Tl&Sep) &Away&Held).
pose proof(YfzE _ _ Next)as B.
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&Capture&child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(lp&Place&Slot).
exact(proj1(YfX2 start y ev rec tail lp bs tx msg fence first B(conj Et(conj Ct Sp))Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~YF u ev).
{ unfold YF in Et|-*;intro E;rewrite Et in E;injection E as<-.
destruct(YaL _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Capture Diff fresh Ct)as(_&_&Ready).
destruct(YhMx y child fresh(YI _ _ _ _ Call M) (YhMy u y child fresh eq_refl(Ready child Et)))as(Full&lc&Place&Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaH y child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(Yf8Z y ev rec tail Fp Tl)as All.
refine(proj1(YfX2 start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All(YhEx y child fresh _(YiK6 y _(Ord _ _ _ Ct0))Full All)Place Slot(conj Parent(conj Sep Away)))).
destruct Held as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
+injection Pair as<- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+exact(Kept p r I b len Rel).
Qed.
Lemma YiK8(start a u:S)ev rec tail lower:mapped u ->(qbb a ev rec u \/YWP start a a u ev rec tail lower) -> ~YF u ev ->~YIG u.
Proof.
intros M[(((Act&_) &_) &_)|(_&_&Capture&child&fresh&kind&msg&Act&Cur&_)]Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_&_&Ready).
destruct(Ready child Act)as(_&_&Seed).
exact(proj2(Seed u M eq_refl)).
Qed.
End QcQt.
Module QcQu.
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
Import Qbrs QbwI QZ QT QU Qf6 Qe0 QdU QaF Qaa QbK Qao QfC QbN QaG Qfo QQ Qbd QwD QAt Qaz QbAf QJ Qab QcQt Qlq Qa9B Qma QgH QN QKi Qap QfN Qae Qad Qa6.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y1N {F}(a z:state 64 F)ev rec tail:=YiK5 a z ev rec tail/\ (forall p,Yev a ev p ->scratchStart<=w2n p ->memory z p=memory a p).
Definition YiK9 {F} op main(start a:state 64 F)ev rec tail:= (forall h y r,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Y1N a y ev rec tail) /\ (forall h y exn,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word y/\Y1N a y ev rec tail).
Theorem YiKA op main(start a out:S)ev rec tail hp:Yu2 a ev rec tail ->Yn a hp ->scratchStart<=w2n rec -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeO a p b len ->w2n b+len<=scratchStart) ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiK9 op main start a ev rec tail ->evaluate(Yz,a)=(None,out) ->Y1N a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap(Success&Failed)Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN0 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNr op Valid))as Fn.
destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YAR main start en z op _ _ rv(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(Y1N a(Yj z)ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YAQ main start en z op _ _ exn(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YF(Yj z)ev/\ FLOOKUP(globals(Yj z))(strlit "cur_cont")=Some(ValWord rec) /\ empty_word(Yj z) /\Y1N a(Yj z)ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez&Cz&Bz& (Heap&l&Pl&Slot) &Keep).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Y1N a(Yj out)ev rec tail).
rewrite End;split.
+split.
*intros p r I b len D q Inside.
change(memory u q=memory a q);rewrite<-(Heap p r I b len D q Inside).
apply Words;destruct Inside as(_&Inside);specialize(Bounds p r I b len D).
pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
split.
-- intros i OffsetIn Alias;subst q;cbn[List.In]in OffsetIn;rewrite Yo in Inside by(change(dimword 64)with 18446744073709551616;intuition lia);lia.
-- intro Alias;subst q;rewrite Yo in Inside by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(YhEy u ev rec).
assert(Same:forall i,List.In i[8;88;232] ->Yl u ev i=Yl z ev i).
{ intros i I;unfold Yl;apply Words;split.
- intros off Off SameAddr;apply YdC in SameAddr;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(Yf8v a ev rec hp p(Yfi a ev rec(proj1 Pack))Fe Hp Low Own).
Qed.
Lemma YiKB op main(start a u:S)ev rec tail l bs tx msg fence first:YaH a ev rec tail ->xinv ev rec tail l a ->Ys2 a bs tx msg fence first ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiK9 op main start a ev rec tail ->evaluate(Yz,a)=(None,u) ->Y1N a u ev rec tail.
Proof.
intros C(Exec&Pack&_) (owns&R&Seg)Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp&_&_&_&H&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
refine(YiKA op main start a u ev rec tail hp Pack H(YcS a ev rec Exec)_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n Yy)with scratchStart in Limit.
exact(N.le_trans _ _ _(proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D)))))Limit).
Qed.
End QcQu.
Module QcQv.
Import QcNs QcNo QCf QcLV QcNr QbwY QkX.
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
Import Qb0 QT Q2M QbW QaF Qao Qb9 Qfo QbE Qah QcM6 QRL Qpx Qqh QQ Qjy Qac Qai Qaq QJ QbD Qab Qaj QcQu Qly QY QaK QN QG QdS QAR Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YiKC {F} op(a:state 64 F)ev rec tail:=forall h y result,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(result,y) -> ( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->Y1N a y ev rec tail.
Lemma YiKD tail input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 -> ((forall e pre,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->evaluate(Ydw(Yh(Yax op)),e)=(None,pre) ->Yi5 pre ev) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall site name args,YdB Yia name=true ->name<>strlit "extend_memory" ->YN site name args ->YcR(Ydw(Yh(Yax op)))h(rjbL h ev rec)site name args) ->YiKC op a ev rec tail) ->YiK9 op Yz a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY a(n2w op)) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6r input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6p input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9o input ctxt s0 k lower a u e e ev rec YgC(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6q a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY a(n2w op)) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6r input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiCA input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiCC _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6q a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:YiKC op a ev rec tail).
{ apply Finish.
2:{ intros h At Eq.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
exact(WWcb h _ Kind At(reached_trans _ _ _ _ _ _ Site At)Eq). }
intros e pre Rl Feq Pre.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(WRcb e f0 Kind Rl Root Feq)as Rooms.
assert(Ie:rjbL e ev rec e).
{ assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Feq);split;[exact(conj(YeB a e ev rec MG Ex)(fun q _=>eq_refl))|];split;[exact(Yee a e ev MG Pb)|];unfold YZ,YaI in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(YiC5 e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter InnerBody Fl.
destruct(YgX YgC _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YGO start x z e site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(YhFV start x z site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
assert(MG:Yx h=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:YZ h).
{ unfold YZ,YaI in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(YfxM start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(WWcb h _ Kind At Root Eq)(YeB a h ev rec MG Ex) (Yee a h ev MG Pb)Ah Run)as((((V&C&E&_) &_) &_) &_).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcQv.
Module Q6p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QCi QbwU QbYl QT QdZ QdU QaF Qao Qfo Qfs Qbn QbM Qbz Qbd Qai QJ Qab QcQv Qly QCf Qma QY QN Qat QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YPY {F}(s pre:state 64 F)ev:=forall rec a,YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).
  Lemma YiKE(s pre:S)ev:YPY s pre ev ->YEa s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
Proof.
intros Keep.
assert(Diff:~(w2n ev+80<=w2n ev))by lia.
split.
- intros rec a Fr Gap Cl Hand Cell;split;[|exact(Keep rec a Fr Gap Cl Hand Cell)].
intros owns(_&_&_&_&_&_&_&Bad&_);contradiction.
- split.
+intros L(_& (_&_&_&_&_& (_&_&_&_&_&_&_&Bad&_) &_) &_);contradiction.
+intros ws item kb(_&_&_&_&_&_&_& (_&_&_&Bad&_) &_);contradiction.
Qed.
Definition YiKF {F} op(a:state 64 F)ev(rec:word 64)tail:=let body:=Yh(Yax op)in(forall h,reached Yz a body h ->Yj h=Yj a ->forall pre rr,evaluate(Ydw body,h)=(rr,pre) ->YaZ rr ->YPY a pre ev) /\ (forall h y r,reached Yz a body h ->Yj h=Yj a ->evaluate(body,h)=(r,y) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,YeO a p b len ->forall x,YC b len x ->memory y x=memory a x).
Lemma YiKG input ctxt s0 k lower(a u:S)op ev rec root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a -> (forall e pre,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->evaluate(Ydw(Yh(Yax op)),e)=(None,pre) ->Yi5 pre ev) ->YiKF op a ev rec tail ->YiKC op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room(Prefix&Heap)h y r At Eq Eval Flow.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(YhFN input ctxt s0 k lower a h y(Yax op)r ev rec root stack tail l hp ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le)Kind Nest X Hp Hi(fun pre rr E L=>YiKE a pre ev(Prefix h At Eq pre rr E L)) (fun pre E=>Room h pre At Eq E)Eval Flow)as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End Q6p.
Module QcQw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbwS QIP QbYi QbwT QdU Qbz Qbd QcQu Q6p QeC QN Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKH(s t:S)ev rec root stack tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YZ s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YPY s t ev ->YlP s t bs tx msg fence first(fun _ _=>True) ->Y1N s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
pose proof(YiKE s t ev Cells)as Pre.
destruct(YhFI s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp Nest X Hp Hi Pre(Y0w t ev))as(Keep&_).
pose proof(YhFL s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp Nest X Hp Hi Pre(Y0w t ev))as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End QcQw.
Module QcQx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QTy QIP Qb3 Qv8 Qan Qlb QeG QaK QN Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiKI sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->Yam x bs pl rows n bo arr tx log builder msg fence first ->YlP x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydf x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
pose proof(Y1P x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Ydf x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_&_&Top).
apply(fresh_low _ _ _ _ Out);unfold YC in Cell;lia.
Qed.
End QcQx.
Module QcQy.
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
Import Qlz QbdE QCi QTy Qbcv QIP Qbcu Qbcq QFa QcM0 Qv8 Qan Qao QbE Qgo Qcr Qaki Qlb QeG QQ Qac QcQx QN Qae Qar Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKJ sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ YlP x z bs tx msg fence first sel.
Proof.
intros Floor Out(RM&Cache&Idx).
split;[|exact(YiKI sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydf x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(YrX x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(YdeY x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
Qed.
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiKK builder(x:S):= (((Ylr e x ev ev ev ev ev ev rec watch/\ (Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ YlP e x bs tx msg fence first sel)) /\ Yae x ev/\YZ x) /\record_words e x rec).
Lemma YiKL builder second early:w2n rec<=w2n watch ->mapped e ->Yb6 e Yc1 Yc0 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y6j(creation_cut early second)e(YiKK builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply YgaG;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as((((_&Cell) &Ix&Pack) &Buf&Ga) &Words).
destruct(YgZF x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
destruct(YiKJ sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz&Step).
assert(Empty:Qlz.Yfm e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(YiV e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygb4 e en second _ M Layout(Yga5 early second e en f args Visit))as ScratchE.
destruct(YgaJ en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(YgaH x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yab hp size)).
{ change(Yn en(Yab hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgaI entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6V entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6W entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End QcQy.
Module QcQz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QCi QbYY Qq0 QZ QT QkX QdZ QiH Qaa Qao Qb9 QbE Qzn QaU Qfs Qbn QQ Qjy QhK Qac Qaq QJ QbD Qab Qaj Q6p Qly QN QG QdS Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YTt(o:S)ev rec q(x:S):=cellP x ev rec q(memory o q) /\Yae x ev/\YZ x.
Lemma YiKM(start x z o:S)site ev rec args p ls rt r q:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec q ->YTt o ev rec q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YTt o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap(_&_&Rx&N32&N40)((Sx&Bank&Cell) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Hz q Rx N32 N40)Cell)]].
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.
Lemma YiKN(start o e pre:S)f ev r: (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yh f)e ->Yj e=Yj o ->Yae o ev ->YZ o -> (forall rec q,YH ev ->w2n rec+104<=w2n ev ->YeR ev rec q ->Ye9 ev rec q ->cellP o ev rec q(memory o q) ->forall site name args,YdB Yia name=true ->name<>strlit "extend_memory" ->YN site name args ->YcR(Ydw(Yh f))e(YTt o ev rec q)site name args) ->evaluate(Ydw(Yh f),e)=(r,pre) ->YaZ r ->YPY o pre ev.
Proof.
intros Kind M Site Eq Buf Arena Writers Run Flow rec q Fr Gap Clear Hand C.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(MG:Yx e=Yx o)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ae:YZ e).
{ unfold YZ,YaI in*;rewrite(f_equal snd MG:globals e=globals o);exact Arena. }
assert(Empty:forall y:S,Qlz.Yfm o y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgQp o ev ev ev ev ev ev rec q Fr Gap Clear Hand(fun _=>True)(fun _ _ _ _=>Logic.I)e pre f r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Cell) &_) &B&A)Enter Eval Good.
assert(Keep:YTt o ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgX YgC _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
exact(YiKM start x z o site' ev rec args p ls rt out q(proj1 M)Root H(path_mapped _ _ _ _ Me At)Fr Gap Clear(conj Cell(conj B A))Enter Eval Good).
- exact(Writers rec q Fr Gap Clear Hand C site name args W Ne Here x p ls rt out z At(conj Cell(conj B A))Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data o e ev rec q _ MG C))Logic.I) (conj(Yee o e ev MG Buf)Ae)).
Qed.
End QcQz.
Module QcR0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QCi Qc1x QIP QFa Qq0 QZ QcLt QiH Qaa Qao Qzn QaU Qqh QQ QhK QXn Qaq QJ QcQy QcQz QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKO(start x z:S)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap((Sx&_) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
intros i Le;unfold Yl;apply Hz;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;try(intro Alias;apply(f_equal(@w2n 64))in Alias);first[rewrite !Yo in Alias by(change(dimword 64)with 18446744073709551616;lia)|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia)];lia.
Qed.
Lemma YiKP sel(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec q ->YiKK e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiKK e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear((((_&Cell) &Ix&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiKM start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiKO start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(Yi5x start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as((D&B&Keys&Writes) &_).
assert(Empty:Yfm e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj _ _))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
- pose proof(proj1(proj1(proj1 Cell)))as Ex.
pose proof(proj1(proj1(proj1 Cz)))as Ez.
exact(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first x z(conj Ex Ix)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A)))).
- exact(YiV e x z _ _ _ _ _ sel Pack(YhOb sel start x z ev rec site args p ls rt r bs tx msg fence first Cs Root Here Mx Fr Gap(proj1 Cell)Buf Ga Enter Body Fl)).
Qed.
End QcR0.
Module QcR1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QB4 QIP QdA QZ QT QcLu QcLx QcLz QcM3 Qod Qan QaF Qaa Qao Qgo Q49 Qqh QsF QQ Qa9 Qac QSp Qai Qaq QJ QbD QcQy QcPK QY QN Qkl QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKQ sel q input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcR(creation_prefix false)e(YiKK e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Index&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi43 input ctxt s0 k lower a u e x ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi63 start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(Ys8 a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6T start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yi1 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yi6O input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YKd input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:Yfm e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- refine(YiV e x z _ _ _ _ _ sel Pack _).
refine(YiV x c z _ _ _ _ _ sel(Ypp x c _ _ _ _ _ sel eq_refl)_).
exact(YiG4 sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yxg bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QcR1.
Module QcR2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QCi QB4 QbYy Qc1u Qbbr QIP Qbcq QFa QI2 QN5 QcM3 QkX QdZ Qan QaF Qao Qgo Qfs Qcr Q49 Qbn QQ Qa9 Qac Qai QJ QcR0 QcR1 QcQy Q6p QY QN QG Qp7 Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKR sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeR ev rec q ->Ye9 ev rec q ->cellP e ev rec q(memory e q) ->YiKK e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ YlP e x bs tx msg fence first sel).
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0(Ix&Lx);split.
- exact(YgS5 x z _ _ _ _ _ _ _ _ _ _ _ _(proj1 D0)Ix).
- exact(YiV e x z _ _ _ _ _ sel Lx(YhOW x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(Yga6 e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiKL e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgX YjF _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(YiKP sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiKQ sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfm e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Ix(Ypp e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma YiKS sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->YPY e pre ev/\record_words e pre rec/\ Yd7 pre bs pl rows n bo arr tx log builder msg fence first/\ YlP e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(YiKR sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(YkM e ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.YdC in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Watch _ Cls Hand Cell)as(((_&Result) &_) &Words).
exact(conj Words Result).
Qed.
End QcR2.
Module QcR3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB4 QIP QdA QFa QcM3 Qaw QdU Qan QaF QbE Qah Qgo QbEx Qcr Qbn Qsr Qpx Qqh QQ Qbz Qac Qai QJ Qab Qaj QcQw Qfs Q6p QcR2 QcQu QeC QY QN QG Qp7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKT root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Y1N a pre ev rec tail/\YPY a pre ev/\record_words e pre rec/\ Yd7 pre bs pl rows n bo arr tx log builder msg fence first/\ YlP a pre bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Chain pre r Run Flow.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YiKS(fun _ _=>True)input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells&Words&Index&Pack).
assert(Q:YPY a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
rewrite<-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _(f_equal(@Yx HostMemory.HostMemory)Ea)Cell). }
pose proof(YiV a e pre _ _ _ _ _ _(Ypp a e _ _ _ _ _ _ Ea)Pack)as Pass.
exact(conj(YiKH a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass) (conj Q(conj Words(conj Index Pass)))).
Qed.
End QcR3.
Module QcR4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q6p QB4 QXM QIP QdA QFa QT Qky QbW QdU QaF Qfo QbE Qah Qgo QaU Q49 Qpx QaM QQ Qbz Qac Qai QJ Qab Qaj QcR3 QcON Qsc QcQu QeC QY QN QG Qp7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Definition YiKU(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:Prop:=forall pre caller ls rt mid,evaluate(creation_prefix d,e)=(None,pre) ->Yx pre=Yx caller ->caller_path YjF(YDn d)caller(YfG d)e ->QJ.entry_call caller(strlit "generic_create")(creation_args d)YbU ls rt ->reached(YfG d)e YbU(set_locals ls(dec_clock caller)) ->Y3p caller(set_locals ls(dec_clock caller))mid t r ->Y1N a pre ev rec tail ->YPY a pre ev ->record_words e pre rec ->Yd7 pre bs pl rows n bo arr tx log builder msg fence first ->YlP a pre bs tx msg fence first(fun _ _=>True) ->Y1N a t ev rec tail.
Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first builder d r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YJS d e ev rec ->evaluate(YfG d,e)=(r,t) ->Yah r ->YiKU a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r ->Y1N a t ev rec tail/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YaC t ev rec).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow After.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
split.
2:{ intros ex Eq;subst r.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiDf input ctxt s0 k lower a u e t d ev rec _ D U P Site Handler Body Low Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[exact St|discriminate Bad]. }
pose proof(YiKT root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRy e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(proj1(Prefix t _ Early eq_refl)).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Index&Pack).
exact(After pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Index Pack).
Qed.
Lemma YiKV root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec) -> (forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec ->evaluate(YfG d,e)=(r,t) ->Yah r ->YiKU a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r) ->YiK9 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfG d)by(rewrite Kind;destruct d;reflexivity).
unfold YiK9;rewrite Decl.
assert(Exit:forall e t r,reached Yz a(YfG d)e ->Yj e=Yj a ->evaluate(YfG d,e)=(r,t) ->Yah r ->Y1N a t ev rec tail/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YaC t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
exact(creation_packet_exit root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first builder d r D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain ContextE Run Flow(After d e t r Kind At Eq ContextE Run Flow)). }
split.
- intros h y v At Eq Run;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run.
destruct(Exit h y _ At Eq Run eq_refl)as(Fields&Stack).
destruct(Stack ex eq_refl)as((V&C&E&_) &_).
exact(conj V(conj C(conj E Fields))).
Qed.
End QcR4.
Module Q4h.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbw Q73 QCi QW6 QIP QbgF QdA QFa QZ QT Qky QcLO QcLx QcMW QcMZ Qod QdZ Qan QaF Qaa QbK Qao Qbo QaG Q62 Qgo Qfs Qkg QsF QQ Qa9 Qac QxL QTM QSp Qai Qaq QJ QcPK QfM QY QN Qkl SiteTracker QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Definition creation_cells(a x:S)ev:=forall rec q,YH ev ->w2n rec+104<=w2n ev ->YeR ev rec q ->Ye9 ev rec q ->(forall i,List.In i Ykh ->q<>(ev+n2w i)%w) ->cellP a ev rec q(memory a q) ->cellP x ev rec q(memory a q).
Definition Ytk(a e o:S)ev rec bs pl rows n bo arr tx log builder msg fence first(x:S):=qbb o ev rec x/\creation_cells a x ev/\record_words e x rec/\ Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ YlP a x bs tx msg fence first(fun _ _=>True).
Lemma YiKW(a e o x z:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->qbb o ev rec z -> (forall q,w2n rec<=w2n q ->memory z q=memory x q) ->creation_cells a x ev ->record_words e x rec ->creation_cells a z ev/\record_words e z rec.
Proof.
intros Fr Gap Ix Iz High Quiet Words.
split.
- intros rec' q Fr0 G Cl Hand Away C.
pose proof(Quiet rec' q Fr0 G Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _(eq_trans(High q(proj1(proj2(proj2 Cl))))(proj2(proj2 Cell))))).
assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YiKX input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->empty_word h ->Yd7 h bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhW(before_mark gc_m1 YbU)h(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(Ix0&Quiet&Words&Index&Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Yi4J input ctxt s0 k lower a u h o ev rec gc_m1 YbU site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi8d h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygim h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8e h x ev Fr Clear)as Outer.
destruct(YC4 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ys8 a u h x z gc_m1 YbU site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Index))(Yi5s x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res. }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yi1 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymo bs tx msg fence first h c addr(Yvp h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(Yi6O input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_&Post&_).
destruct(Yfq x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YKd input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz). }
destruct(YiKW a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiV a x z _ _ _ _ _ _ Pack _).
refine(YiV x c z _ _ _ _ _ _(Ypp x c _ _ _ _ _ _ eq_refl)_).
exact(YiG4(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yxg bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End Q4h.
Module QcR5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcMT Qsr QYz QCi QB4 QXM Qc1u Qbbr QIP QFa QI2 QZ QU Qky QVm QdU QFI Qgo QaU Qfs QRN Qbn QaM QQ Qbz Qac QJ Qab Qaj QcR4 QcQu QcQt QcQw Q6p QeC QN Qp7 Qar Qa6 Q4h QbwK QbYc QbYa QbwT Q62.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKY(a mid t:S)ev rec tail:Yj t=Yj mid ->Y1N a mid ev rec tail ->Y1N a t ev rec tail.
Proof.
intros E;unfold Y1N,YiK5,YDQ,Yl.
now rewrite(f_equal memory E:memory t=memory mid).
Qed.
Lemma YiKZ(s t:S)ev rec root stack tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YZ s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->creation_cells s t ev ->YlP s t bs tx msg fence first(fun _ _=>True) ->Y1N s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Keep:Y3I s t ev).
{ intros x Own High.
destruct(Y8Q s root stack ev rec tail l hp x Nest X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp Nest X Hp Hi x Own High)as(_&Hand&_).
exact(proj2(proj2(Cells rec x Fr Gap Cls Hand Away Cell))). }
pose proof(YhFK s t ev rec tail l Fr Gap X(fun x=>Cells rec x Fr Gap)Keep)as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
Lemma YiKa root stack tail l(a mid post w:S)ev rec bs tx msg fence first r:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->creation_cells a mid ev ->YlP a mid bs tx msg fence first(fun _ _=>True) ->Yj post=Yj mid ->mapped post ->evaluate(QFI.after_started,post)=(r,w) ->YaZ r ->Y1N a w ev rec tail.
Proof.
intros Nest X Arena Chain Quiet Pass E M Run Flow.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Q:creation_cells a post ev).
{ intros z q F G Cl H Away C.
exact(cellP_data mid post _ _ _ _(f_equal(@Yx HostMemory.HostMemory)E)(Quiet z q F G Cl H Away C)). }
apply(YiKZ a w ev rec root stack tail l bs tx msg fence first Nest X Arena Chain).
- intros z q F G Cl H Away C.
exact(Y4j _ post w ev z 1 _ q _ started_tail_checked M F G(proj1 Cl)(Q z q F G Cl H Away C)Run Flow).
- destruct(YkM a ev rec 112 Fr Gap(proj1 X)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.YdC in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykh ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qa6.YdC in E0;change(dimword 64)with 18446744073709551616 in*;cbn[Ykh List.In]in I;intuition lia. }
pose proof(proj1(proj1(Q rec _ Fr Gap Cls Hand Away Cell)))as St.
refine(YiV a mid w _ _ _ _ _ _ Pass _).
refine(YiV mid post w _ _ _ _ _ _(Ypp mid post _ _ _ _ _ _ E)_).
exact(YhOW post w _ _ _ _ _ _(refund_stack _ post w ev rec 1 _ started_tail_checked M Fr St Run Flow)).
Qed.
Definition YiKb(a mid:S)ev rec tail bs tx msg fence first(rr:option(result 64)):Prop:= (creation_cells a mid ev/\YlP a mid bs tx msg fence first(fun _ _=>True)) \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) \/ (exists ex,rr=Some(Exception(strlit "EvmErr")ex))) /\ Y1N a mid ev rec tail).
Definition YiKc(a e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:Prop:=forall en mid rr,reached(YfG d)e YbU en ->evaluate(YbU,en)=(rr,mid) ->Yah rr ->YPY a en ev ->record_words e en rec ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->YlP a en bs tx msg fence first(fun _ _=>True) ->YiKb a mid ev rec tail bs tx msg fence first rr.
Lemma YiKd root stack l(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->mapped e ->Yah r ->YiKc a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder ->YiKU a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r.
Proof.
intros Nest X Arena Chain Me Flow Body pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Ix Pass.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZO d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YPY a en ev).
{ intros c q Fr Gap Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr Gap Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YiV a pre en _ _ _ _ _ _ Pass(Ypp pre en _ _ _ _ _ _ Eq))as Pn.
clear Eq.
pose proof(fun rr Call F=>Body en mid rr At Call F C W Index Pn)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- apply(YiKY a mid t ev rec tail Back).
destruct(Step _ Throw eq_refl)as[(Q&P)|(_&Result)];[|exact Result].
exact(YiKZ a mid ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q P).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVm.frame_set_var mid _ val _).
apply(YiKY a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q&P)|([Eq|(ex&Eq)] &Result)].
+assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiKa root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4R post w _ Hs Tail)as(ret& ->).
refine(YiKY a mid w ev rec tail _ Result). rewrite(QFI.started_skip post w ret Hs Tail). exact F.
+discriminate Eq.
Qed.
End QcR5.
Module QH6.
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
Import HostMemory.
Import extra.
Import QgL QdA QZ QU Qan Qgo QzS QN Qdf Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YXa(w:S)bs pl rows n bo arr tx log builder msg fence first:Ywv w msg ->Yd7 w bs pl rows n bo arr tx log builder msg fence first ->Ybu w bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\ exists m ca sender sp fp,Ya w(strlit "cm")m/\ Yl w m 32=panSem.Word ca/\Ycj w bs tx msg fence first ca/\ Yl w m 16=panSem.Word sender/\Yct bs tx msg fence first w sender/\ Ya w(strlit "child_mark")sp/\Ya w(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros(b&pl0&rows0&n0&bo0&arr0&t&log0&builder0&f&i&m&ca&sender&sp&fp& (R0&_&Fields&Links) &_&Floor&Cm&Addr&K&Snd&Key&Rest) (R&_&Reads).
pose proof R as(hp&_&_&_&Ptr&_&_&_&Tx&Fence&Msg&Bound&B&T&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&B0&T0&_).
rewrite B in B0;injection B0 as<-;rewrite T in T0;injection T0 as<-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
assert(Move:forall k,Ycj w bs tx msg f i k ->Ycj w bs tx msg fence first k).
{ intros k(Al&Low&X& (h&old&fresh&warm&P&A&L&G&_&_&_&_&Tail) &Own).
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))). }
exists m,ca,sender,sp,fp.
refine(conj Cm(conj Addr(conj(Move ca K)(conj Snd(conj _ Rest))))).
destruct Key as[L|H];[now left|right;exact(Move sender H)].
Qed.
End QH6.
Module QcR6.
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
Import QbZM QgL Qbi5 QSS QwQ Qbfg Qbf6 QIP QdA QFl Qb3 Qez QT QEd QU QcLH Qan QaF Qah Quh Qgo QQ QbM Qa9 Qac Qai QJ Qab Qaj Qcy QcPK QY QN Qat Qdf QG QaT QbC Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKe {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Ybu s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Yd7 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&Read&Floor&Links) (_&Gap).
refine(conj R(conj _ Read)).
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh _ Tx Member)as(pre&item&post&ListEq& (Slot&Size&_)).
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Links _ Member)as(h&row&H&Cell&Tr).
pose proof(proj2 Slot)as Field.
rewrite Field in Cell;injection Cell as Eq.
pose proof(Floor _ _ Member Field)as Bound.
pose proof(Ya9 s hp h item row(proj1(proj1 Group item It))(proj1 Tr)Eq)as Same;subst row.
exists hp,item;refine(conj Ptr(conj Slot(conj(conj(proj1(proj1 Group item It))(proj2 Tr))(conj Size _)))).
lia.
Qed.
Theorem YiKf input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Yct bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->YsS en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YYc input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yos tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(YgSu en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(Ygnt en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiKg input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Yct bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YlP s t bs tx msg fence first(fun _ _=>True).
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(proj1(YYc input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J))as Order.
pose proof(YiKe s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\YlP s z bs tx msg fence first(fun _ _=>True)).
{ intros g z val At E Arg Get.
pose proof(Yef s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yci s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycb g z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YWd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y1h input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yci g z _ _ _ _ _ _ Keep Created).
- refine(YiV s g z _ _ _ _ _ _(Ypp s g _ _ _ _ _ _ E)_).
exact(YiG4(fun _ _=>True)input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor ca(Yxg bs tx msg fence first g ca Kg(proj1(proj2 L)))Arg(Yi1 s g _ _ _ _ _ _ _ _ _ _ _ _ IxS(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))). }
unshelve epose proof(Ygg1 s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Ysm z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yci z u _ _ _ _ _ _(fun X H=>proj1(Yxh z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(YiKf input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as Move.
refine(YiV s z t _ _ _ _ _ _ Rz _).
pose proof(Yq2 z u t _ _ _ _ _(Yxh z u _ _ _ _ _ hp top Frame) (Yq2 u last t _ _ _ _ _ Move(YwG last t _ _ _ _ _ End)))as Tail.
intros X Rx;destruct(Tail X Rx)as(Rt&Fix0);split;[exact Rt|].
intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell).
Qed.
End QcR6.
Module QcR7.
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
Import QgL QwQ Qc2N QIP QFl QbfY Qez QlV QZ QU QcLI QD4 QcLQ Qan QaF QQ QbM Qac Qai QJ QcR6 QY QN Qdf QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiKh bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Ycj s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgM,s)=(None,z) ->YlP s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi4T s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3y input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoH b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUG c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya8 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(YhPD c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YiKg input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(YiV s e z _ _ _ _ _ _ _(YiV e f z _ _ _ _ _ _ Nonce(Ypp f z _ _ _ _ _ _ F))).
assert(Move:YsS s e bs tx msg fence first).
{ refine(Yq2 s a e _ _ _ _ _(YwG s a _ _ _ _ _ A)_).
refine(Yq2 a b e _ _ _ _ _(proj2 Step)_).
refine(Yq2 b c e _ _ _ _ _(YwG b c _ _ _ _ _ B)_).
exact(Yq2 c v e _ _ _ _ _ Marked(YwG v e _ _ _ _ _ E)). }
intros X Rx;destruct(Move X Rx)as(Re' &W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QcR7.
Module QcR8.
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
Import Qbc QgL Qc20 Qc1u Qc8Y QIP QI2 Qb3 QT QU Qan Qah Qgo QQ Qac QSp Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiKi sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YlP en z bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Time Sponge Ix Addr Created Sp Low Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yi1 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof(Yci en x bs tx msg fence first target(Ya4 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlY x bs tx msg fence first target Cx(proj2(proj2 I)))as(Tx&Bl).
pose proof(YhYq sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D At U P B(N.le_trans _ _ _ Time Ck)Sponge target Tx Bl eq_refl(proj1 I))as Keep.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q G.
change(memory last q=memory en q).
rewrite(f_equal fst Data:memory last=memory u).
exact(Yi40 input ctxt s0 k x y target _ q sp lower bs pl rows n bo arr tx log builder msg fence first D At(proj1 I)(or_intror Tx)eq_refl Sp G(N.le_trans _ _ _ Low G)U P B(N.le_trans _ _ _ Time Ck)). }
refine(Y6f en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YiV en y last _ _ _ _ _ sel(YiV en x y _ _ _ _ _ sel(Ypp en x _ _ _ _ _ sel eq_refl)Keep) (YhOW y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QcR8.
Module QcR9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import QaC QOl QUx QgL QIP Qb3 QeP QZ QU Q8q QcLh QkJ Qao Qgo Qsr QQ QYK Qbm Qab QN Qau Qae QcN Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_warm_packet sel {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->Yky s msg 152 ->Ya s(strlit "contract_address")ca ->Ycj s bs tx msg fence first ca ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YuG,s)=(None,t) ->YlP s t bs tx msg fence first sel/\ (forall q,w2n Yy<=w2n q ->memory t q=memory s q).
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi59 s t ev(Yq r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yq r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yij s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi57 en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
split.
- intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiT en bs tx msg fence first O X Rm(Ya4 s en _ _ _ _ _ Entry X Old))as Joined.
assert(Bs:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(Tx:Both tx 72)by(left;left;right;split;reflexivity).
assert(Msg:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yi58 en fin bs tx msg fence first r hp ca(n2w 1)rv Both Bs Tx Msg Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)as(Post&Keep&_).
split.
+exact(Yey t bs tx msg fence first X Both(YhO fin t bs tx msg fence first Both Exit Post)(fun b len I=>or_intror I)).
+intros b len q Part _ _ Cell.
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin), (Keep b len q(or_intror Part)Cell).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
- intros q Hi;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(YeWs en fin hp r ca(n2w 1)rv Re H Lim Me Tab Key V SetCall q Hi).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
Qed.
End QcR9.
Module QcRA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import Qbw QaD QUx QgL QIP QZ QT QU Qky Q8q Q5Y QkJ Qao Qbo Qsr QsF QQ Qkm Qaq QJ Qab Q4h QcR9 QfM QjN QN Qkl SiteTracker Q5x Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKj(s z:S)p ls rt rv:mapped s ->QJ.entry_call s(strlit "warm_address")QUx.Yo3 p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->exists t,evaluate(YuG,s)=(None,t) /\Yj t=Yj z.
Proof.
intros M(vs&Args&Look&Tick)Run.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
assert(Value:rv=ValWord(n2w 0)).
{ set(en:=set_locals ls(dec_clock s))in*.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),en)=(Some(panSem.Return rv),z))in Run.
destruct(YaE warm_mark _ en z rv eq_refl Run)as(mid&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as E _;exact(eq_sym E)|discriminate End]. }
subst rv;apply N.eqb_neq in Tick.
unfold YuG;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Tick,fix_clock_evaluate,Run.
assert(OK:bool_decide(shape_of(ValWord(n2w 0:word 64))=One)=true)by(apply bool_decide_spec;reflexivity). rewrite OK. eexists;split;reflexivity.
Qed.
Lemma YiKk(a e o s:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yl s ev 168=Yl s msg 152 ->Yky s msg 152 ->Ya s(strlit "contract_address")ca ->Ycj s bs tx msg fence first ca ->YN site(strlit "warm_address")args ->YhW(before_mark gc_m2 Yhs)s(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
assert(E:x=s/\args=QUx.Yo3).
{ change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeOB _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
pose proof(Yi5D s o ev rec site _ M Fr Gap(Yi5C s ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Link)Here s p ls rt r z Route Ix Enter Body Fl)as Iz.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y40(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKj s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(Yfq s ev rec Ex)as(sp&_&Low&High).
destruct(Y9S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)as(_&_&It&_).
destruct(creation_warm_packet(fun _ _=>True)s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)as(Pass&Above).
assert(H:forall q,w2n rec<=w2n q ->memory z q=memory s q).
{ intros q I;rewrite<-(f_equal memory Exit:memory t=memory z);apply Above;change(w2n Yy)with scratchStart;lia. }
destruct(YiKW a e o s z ev rec Fr Gap Ix Iz H Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj(YfE t z _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)_)))).
refine(YiV a s z _ _ _ _ _ _ Pack _).
exact(YiV s t z _ _ _ _ _ _ Pass(Ypp t z _ _ _ _ _ _(eq_sym Exit))).
Qed.
End QcRA.
Module QcRB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc1u QNq QIP QI2 Qas QZ QT Qpm QU Qaa Qao QaN QaI Qb9 Q62 Qbn Qkg Qte QQ QuM Qjh QXn Qaj Q4h QlW QN QaA Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKl(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykh) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->Live x ->qbb o ev rec z ->Live z.
Proof.
intros Fr Gap G D B Keep(Ix&Quiet&Words&Idx&Pack)Iz.
assert(Low:YlS x z).
{ refine(conj G(conj D(conj B _))).
intros q H;apply Keep;intros i I;apply Yq3;[exact Fr|cbn[Ykh List.In]in I;intuition lia|lia]. }
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F Gp Cl Hand Away C.
pose proof(Quiet rec' q F Gp Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _ _)).
+assert(Eq:forall j,List.In j[8;232] ->Yl z ev j=Yl x ev j).
{ intros j J;unfold Yl;apply Keep;intros i I Eq;apply YdC in Eq;cbn[Ykh List.In]in J,I;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
intros b c H K;rewrite Eq in H,K by(cbn;auto);exact(proj1(proj2 Cell)b c H K).
+refine(eq_trans(Keep q _) (proj2(proj2 Cell))).
intros i[<-|I];[apply(proj1 Hand);cbn;auto 8|exact(Away i I)].
- intros i L;rewrite<-(Words i L);unfold Yl;apply Keep.
intros j J E;apply(f_equal w2n)in E.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(j<280)by(cbn[Ykh List.In]in J;intuition lia).
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)(fun k _=>f_equal(fun g=>FLOOKUP g k)G)ltac:(now rewrite G)D B(proj2(proj2(proj2 Low))))).
- exact(YiV a x z _ _ _ _ _ _ Pack(YhOW x z _ _ _ _ _ _(refund_memory x z Low))).
Qed.
Lemma YiKm(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(YiKl x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Yqf o x z ev rec E(proj1 L))).
Qed.
Lemma YiKn(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->Ywn[64;72;184]dst val=true ->Live x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->Live z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1 L)as Ix.
pose proof(Yfxl x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiKl x z Fe Gap(proj2(Ybm _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykh]in In|-*;tauto.
Qed.
Lemma YiKo(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Live x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->Live z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(Yfxk x z o ev rec r Mx Fe Gap(proj1 L)Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1 L)))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEo HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBb _(Yn2 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9I entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiKl x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykh List.In]in I|-*;tauto.
Qed.
End LocalWrite.
End QcRB.
Module QcRC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas Qao Q62 QVd QbO1 Qte QQ Qac Q3F Qaq QbD Q4h QcRB QN Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKp root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YN site f args ->YcR root h Live site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 L)as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykh) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykh List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(Yfxj root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiKl a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap(YfXr c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHG c z ev _ YbOU r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(YfxV root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXq Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiKl a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap(YfXs c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHG c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
End LocalWrite.
End QcRC.
Module QcRD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU QIP Qbbs Qas Qao Qte QQ QXn Qaq QbD Q4h Qnl QN QLm Qkj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKq root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcP f=true ->YN site f args ->YcR root h Live site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At L Enter Run Flow.
destruct L as(Ix&Quiet&W&Idx&Pack).
pose proof(proj1(proj1 Ix))as Sx.
pose proof(YXD root h o ev rec site f args M Fr Gap Check Here x p ls rt r z At Ix Enter Run Flow)as Iz.
destruct(YEI root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F G Cl Hand Away C.
pose proof(Quiet rec' q F G Cl Hand Away C)as Cell.
exact(YDD root h ev rec' q _ M Fr G(proj1 Cl)site f args Check Here x p ls rt r z At Cell Enter Run Flow).
- intros i I.
exact(proj2(YgXG root h ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Check Here x p ls rt r z At(conj Sx(W i I))Enter Run Flow)).
- refine(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1 Sx))Idx)_ _ D B Low)).
+intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+apply Keys;now left.
- refine(YiV a x z _ _ _ _ _ _ Pack _).
apply YhOO.
+intros X R;refine(Yje x z _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
+intros q _ H;exact(Low q H).
Qed.
End LocalWrite.
End QcRD.
Module QcRE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc QdA Qas QBj QfX Qky Q5e Qan QaF Qao Qbo QDc Qbn QpN QAe QQ Qa9 Qac Qai Qaq QJ QcOI Q4h QcRC QcRB QcRD Q9f QfM QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKr(s t:S)stmt r writers:Yjp YL7(YGE writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Live s -> (forall site f args,writers f=true ->YN site f args ->YhW stmt s Live site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiKm a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fe Gap)as T.
refine(YEz stmt s Live(fun p=>YL7 p||arithmetic_read_only(arithmetic_reader 5)p) (YF1(YGE writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdD _(Yb3 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YL7 in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXi in Rc;subst q.
exact(YiKo a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiKn a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Yug;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold YGE in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Yug.
exact(YiKq a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yug;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Yug.
exact(YiKp a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Yug.
exact(YiKp a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
Lemma YiKs input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcC bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->evaluate(before_mark gc_m1 YbU,h)=(r,t) ->YaZ r ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiKr a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r Y1g(proj1 YiDI)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold Y1g in Name;apply bool_decide_spec in Name;subst f.
destruct L as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiKX input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End QcRE.
Module QcRF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdA Qcx Quz Qas QjP QBj Qky Q5e Qan QaF Qao Qbo QaU QCS Qbn QaM QQ Qa9 Qac Qai Qaq QJ Qab Qaj QcOI Q4h QcRE QcRB Q9f QfM QN QG QSE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKt(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Live y) ->Yjp YL7(YGE arm)yes=true -> (forall u,reached YbU en yes u ->forall site f args,arm f=true ->YN site f args ->YhW yes u Live site f args) ->reached YbU en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached YbU en b m/\Live m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached YbU en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhd _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEM _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiKm a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaZ v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiKr a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiKm a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma YiKu input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcC bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->evaluate(YbU,h)=(r,t) ->Yah r ->let P:=Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbU h Yhs m/\P m/\evaluate(Yhs,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(YiKt a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiDI))_(reached_root _ _)Run Flow).
- intros y v;exact(YiKs input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma YiKv input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcC bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall m,reached YbU h Yhs m ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->forall site f args,YPA f=true ->YN site f args ->YhW(before_mark gc_m2 Yhs)m(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) -> (forall x,reached YbU h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhW gc_col x(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(YbU,h)=(r,t) ->Yah r ->let P:=Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbU h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiKu input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiDI as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Yhs,m)=(v,y) ->YaZ v ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(YiKr a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v YPA K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(YiKt a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r YRv M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YRv in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiKm a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End QcRF.
Module QcRG.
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
Import HostMemory.
Import extra.
Import Qbw QUx QgL QIP Qb3 QT QU QcLb Qky Q5e QcLg Q9p Q9q Q8q Q5Y Qod QkJ QaF Qao Qbo QaU Qsr QsF QQ Qac Qai Qkm Qaq QJ Qab QcR8 Q4h QcRA QcRF QfM QjN QY QN Qkl SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiKw input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8j s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhW(before_mark gc_m2 Yhs)s(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi5E s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi53 input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site R DRun Low M Fr Gap Here(Yi5J s ev M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5I)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YfU _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yis(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfq w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKi(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
pose proof(proj1(Yi4w input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(YiKW a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiV a w z _ _ _ _ _ _ Pack _).
exact(YiV w en z _ _ _ _ _ _(Ypp w en _ _ _ _ _ _ eq_refl)Pass).
Qed.
Lemma YiKx input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y8t h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Yky h msg 152 ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall m,reached YbU h Yhs m ->Yi8j m ev bs tx msg fence first ca ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->forall site args,YN site(strlit "account_deployable")args ->YhW(before_mark gc_m2 Yhs)m(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) -> (forall x,reached YbU h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhW gc_col x(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(YbU,h)=(r,t) ->Yah r ->let P:=Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbU h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiKv input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8k input ctxt s0 k lower a u h m ev bs tx msg fence first D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YPA in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiKk a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiKw input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End QcRG.
Module QcRH.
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
Import HostMemory.
Import extra.
Import QcLM Qbw QFV QUx QgL QGM Qb3 QT QU QcLb Qan Qaa Qao QaG Qgo Qsr QQ Qa9 QxL Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiKy input ctxt s0 k lower(s z:S)b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->w2n YG<=w2n bs ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ycj s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->Yal bs tx ->YF s ev ->QJ.entry_call s(strlit "is_account_alive")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->let q:=set_var(strlit "alive")val(set_locals(locals s)z)in YF q ev/\Yd7 q bs pl rows n bo arr tx log builder msg fence first/\ Ycj q bs tx msg fence first ca/\Ya q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev(vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4w input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&_).
pose proof(Yci en z bs tx msg fence first ca Pass(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
split.
- change(YF z ev);unfold YF.
rewrite(Y8a en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- refine(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yci z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz)_)).
unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Lemma YiKz(s t:S)ev bs pl rows n bo arr tx log builder msg fence first ca:YH ev ->YF s ev ->gas_step s t ev ->Y1F s t ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ycj s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->Ycj t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca.
Proof.
intros Fr Act(G&D&B&W)Names Ix Created K.
assert(Outer:Yi5g s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC4 s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
split;[exact(YT1 s t bs tx msg fence first ca Pass Created)|].
unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
End QcRH.
Module QcRI.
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
Import QaC QbcY Qbcb Qbce QIP Qb3 Qbcj QeP Qbcn Qbci Qb9g Qb9m QT QU QcLc QcMd Qan QaG Qah Qgo Qsr QQ QbM Qac Qai QJ QgT Qab QnN QY QN Qat QrE QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YiL0 sel input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->YlP s t bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory t q=memory s q).
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZy _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(Ypp s t _ _ _ _ _ _ Eq)|].
intros q _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycs s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf48 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoN s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgZY x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4x input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxW ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YxW;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya8 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgZp input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi92 a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(YfE y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
2:{ intros cell High.
rewrite(f_equal memory Et:memory t=memory b),(window_high _ _ _ _ _ _ Out cell High), (f_equal memory Ea:memory a=memory y),(Yf3d x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark cell), (f_equal memory Ex:memory x=memory s);[reflexivity|change(w2n Yy)with scratchStart;lia]. }
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiT x bs tx msg fence first O X R(Ya4 s x _ _ _ _ _ Ex X Old))as Joined.
assert(BsO:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(TxO:Both tx 72)by(left;left;right;split;reflexivity).
assert(MsgO:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YgZU x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined BsO TxO MsgO)as(Y&Keep).
pose proof(Yey y bs tx msg fence first X Both Y(fun _ _ I=>or_intror I))as Ry.
split.
- exact(Ya4 b t _ _ _ _ _ Et X(Pass X(Ya4 y a _ _ _ _ _ Ea X Ry))).
- intros base len cell Own _ Bound InCell.
assert(Same:memory y cell=memory x cell).
{ apply(Keep cell cell);split;[lia|exists base,len;exact(conj(or_intror Own)InCell)]. }
destruct Ry as(hy&_&_&_&PtrY&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in PtrY;rewrite H in PtrY;injection PtrY as<-.
destruct(Bounds base len Own)as(_&_&EndB).
unfold YC in InCell.
rewrite(f_equal memory Et:memory t=memory b),(window_low _ _ _ _ _ _ Out cell), (f_equal memory Ea:memory a=memory y),Same,(f_equal memory Ex:memory x=memory s);[reflexivity|lia|lia].
Qed.
End QcRI.
Module QcRJ.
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
Import QbaF QgL QbcY QIP Qb3 QT QU QcLx Qan QQM QaG Qah Qgo Qsr QQ QbM Qa9 Qac QSp Qai Qaf QJ QcRI QcPK Qfn QnN QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YiL1 sel input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->YlP en z bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya8 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yci en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6O input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yci e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWy mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Yt1 e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YMC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya8 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YiL0 sel input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoN mid x _ _ _ _ eq_refl Bk)Ixx)as(P2&High).
pose proof(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlY e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
split.
- pose proof(YiG4 sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
refine(YiV en e z _ _ _ _ _ _(Ypp en e _ _ _ _ _ _ eq_refl)_).
refine(YiV e mid z _ _ _ _ _ _ P1 _).
refine(YiV mid x z _ _ _ _ _ _(Ypp mid x _ _ _ _ _ _ eq_refl)_).
exact(YiV x last z _ _ _ _ _ _ P2(Ypp last z _ _ _ _ _ _ Frame)).
- intros q H;rewrite(f_equal memory Frame:memory z=memory last),(High q H).
exact(YKd input ctxt s0 k e mid value q sp lower bs pl rows n bo arr tx log builder msg fence first D Root(proj1 Ie)target(or_intror Tx)eq_refl Sp H ltac:(lia)U P Get ltac:(lia)).
Qed.
End QcRJ.
Module QcRK.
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
Import HostMemory.
Import extra.
Import Qbw QbcC QUx QgL QIP Qb3 QT QU Qky QcLf QcMf QcLr QcLq Q9p Q9q Q8q Q5Y QkJ Qcl QaF Qao Qbo QaG QaU Qsr QsF QQ QbM QfP Qac Qai Qbm Qkm Qaq QJ Qab QcRG QcRH QcRJ Q4h Qbu QfM QjN QY QN Qkl SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiL2 input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8j s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhW(before_mark gc_m2 Yhs)s(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi5E s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi51 input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site R DRun Low M Fr Gap Here(Yi5r input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5I)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYV,YgYZ in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi59 s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw), (YYo en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKy input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5q ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKz q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci x en bs tx msg fence first ca(Ya4 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfq x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YiL1(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass&High).
destruct(Yi95 input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_&Post&_).
destruct(YiKW a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q&WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(YiV a x z _ _ _ _ _ _ Pack _).
exact(YiV x en z _ _ _ _ _ _(Ypp x en _ _ _ _ _ _ eq_refl)Pass).
Qed.
Lemma YiL3 input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y8t h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Yky h msg 152 ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall x,reached YbU h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhW gc_col x(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(YbU,h)=(r,t) ->Yah r ->let P:=Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbU h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiKx input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiL2 input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End QcRK.
Module QcRL.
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
Import HostMemory.
Import extra.
Import Qbw QW6 QgL QwQ QIP QdA Qb3 Qez QT QU Qky QcLH QDt QAO QcLP QcMg Qxy Qan QaF Qao Qbo Qgo Qkg Qte QsF QQ QbM QfP Qac Qai Qaq QJ Q9G QcR6 Q4h QfM QY QN Qkl Qdf SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiL4(x:S)child bs pl rows n bo arr tx log builder msg fence first:YI8 x child msg ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Ybu x bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\ exists sender,Ya x(strlit "sender_address")sender/\Yct bs tx msg fence first x sender.
Proof.
intros(b&pl0&rows0&n0&bo0&arr0&t&log0&builder0&f&i&ca&sender&_&_& (R0&_&Fields&Links) &Name&Key&_&Floor&_) (R&_&Reads).
pose proof R as(hp&_&_&_&Ptr&_&_&_&Tx&Fence&Msg&Bound&B&T&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&B0&T0&_).
rewrite B in B0;injection B0 as<-;rewrite T in T0;injection T0 as<-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
exists sender;split;[exact Name|].
destruct Key as[Sep|(Al&Low&X& (h&old&fresh&warm&P&A&L&G&_&_&_&_&Tail) &Own)];[now left|right].
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))).
Qed.
Lemma YiL5 input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Yto Yc4) ->reached YbU en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YI8 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhW root h(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Bank&Quiet&Words&Ix&Pack)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YPu x site _ args p ls rt Here Enter)).
- exact(proj2(Ys8 a u h x z Yto Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi96 h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiL4 x child bs pl rows n bo arr tx log builder msg fence first(YiAx h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QW6.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdA.Yct bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yci x c _ _ _ _ _ _(Qb3.Ya4 x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qkg.qbb o ev rec z).
{ refine(Yi4P input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Yqf o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))). }
destruct(Yfq x ev rec(proj1(proj1 Bank)))as(sp&Sp&LowSp&Hi).
destruct(Yi46 input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post&High).
destruct(YiKW a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q&W).
pose proof(proj1(YYc input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(YiKe z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(YiV a x z _ _ _ _ _ _ Pack _).
refine(YiV x c z _ _ _ _ _ _(Ypp x c _ _ _ _ _ _ eq_refl)_).
exact(YiKg input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QcRL.
Module QcRM.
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
Import HostMemory.
Import extra.
Import QgL QU Qky Q2E Qxy Q9q QkJ QaF Qbo QaU QQ Qac Qai Qaq QJ Qab Q9G QcRK QcRL Q4h QcOX QcOY QfM QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiL6 input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YK3 a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycj en bs tx msg fence first ca ->Yky en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->evaluate(YbU,en)=(r,t) ->Yah r ->let Q:=Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first in Q t \/exists m last,reached YbU en Yc4 m/\Q m/\evaluate(Yc4,m)=(r,last) /\Yj t=Yj last/\ (exists child,YI8 m child msg) /\ (forall site args,YN site(strlit "increment_nonce")args ->YhW(before_mark Yto Yc4)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y8t en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbU en Yhs w ->YiE0 msg a w ev).
{ intros w At;exact(proj2(YiE2 input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbU en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YI8 h child msg).
{ intros branch h At Kind;refine(YiDz msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiE1 msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiL5 input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiL3 input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r D U P Site R Body Low M Gap Sender Arg Key Link Init(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce Yc4 m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End QcRM.
Module QcRN.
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
Import HostMemory.
Import extra.
Import QIP QBD Qk9 Qql QT QcLR QkX Qaw QaF Qao Qbo Qah QQ QfP Qac QXn Qai Qgv Qaq QJ Q4h QfM Qpz QY Qnl QN Qkl SiteTracker Qds QG Qn2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiL7 input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhW(before_mark mark body)h(Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
pose proof(Yi4U input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxf _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMX start a Yz lower site' x args Map(Qaw.Yac _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKJ(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YX6(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSx(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia. }
destruct(YiKW a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz&Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+intros key I;cbn[YmU List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(YiV a x z _ _ _ _ _ _ Pack _).
apply YhOO;[|intros b _ L;exact(Keep b L)].
intros X R;refine(Yje x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yzh List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcRN.
Module QcRO.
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
Import HostMemory.
Import extra.
Import QgL Qcx Quz QjP Qkp QU Qky Q5e Q2E Qxy QcLT QkJ QaF Qbo QaU QCS Qbn QaM QQ Qac Qai QJ Qab Qaj QcRM QcRN Q4h QcOL QcRE QcRB QY QN QG QSE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yto Yc4).
Theorem YiL8 input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YK3 a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycj en bs tx msg fence first ca ->Yky en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->evaluate(YbU,en)=(r,t) ->Yah r ->let Q:=Ytk a e o ev rec bs pl rows n bo arr tx log builder msg fence first in Q t \/exists h z w last v,reached YbU en Yc4 h/\Q h/\Yj t=Yj z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yit w/\Q w/\ evaluate(Yit,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiL6 input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaZ v ->Q pre).
{ intros pre v Prefix Good.
refine(YiKr a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v YUZ YiDS Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YUZ,YRv in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiL7 input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first Yto Yc4 site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Yto(Seq Yit(panLang.Return(panLang.Const(n2w 1))))w Yc4 h/\ reached YbU en(Seq Yit(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq Yit(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhd _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YEM _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiKm a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiKm a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDT w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End QcRO.
Module QcRP.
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
Import HostMemory.
Import extra.
Import QgL Qyp QU Qky QcMT Q2E Qxy QkJ QaF Qte QQ Qac Qai QJ QcOd QcRO QcR5 Q4h Qsc QcQu QzS QY QN QG Qp7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiL9 input ctxt s0 k lower(a u e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->w2n rec+104<=w2n ev ->YJS d e ev rec ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfG d)e YbU en ->YK3 a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca/\Yky en msg 152) -> (forall w last v,reached Yz a Yit w ->Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywv w msg ->evaluate(Yit,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Y1N a last ev rec tail) ->YiKc a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder.
Proof.
intros D start U P Site Handler Body Low Me Gap(_&_&Setup)Journal Sender Child en t r At Run Flow Cells Words Index Pass.
destruct(YZO d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YhJ e pre en ev rec Eq(conj Banks Buffer))(conj _(conj Words(conj Index Pass)))).
intros c q Fr G Cl Hand _;exact(Cells c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(YiL8 input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)as[(_&Q&_&_&Pack)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ left;exact(conj Q Pack). }
assert(F:Yq7 r).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiED input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1 Live)))Call Rest F)as Launch.
right;split.
- destruct Cases as[(_&Ret)|(_&Err)];auto.
- refine(YiKY a last t ev rec tail Exit(Child w last v(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Iw Launch Test _)).
destruct Cases as[(-> &_)|(-> &Err)];auto.
Qed.
End QcRP.
Module QcRQ.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdA QZ Qxy QdU QkJ QaF QbE Qah Qpx QQ Qbz Qac Qai QJ Qab QcRP QcR4 QcR5 Q4h Qsc QcOc QcQu QzS QeC QY QN QG Qp7 QdJ Qkh Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLA root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec) ->Yl a ev 168=Yl a msg 152 ->Yky a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb8 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) -> (forall d e,reached Yz a(YfG d)e ->Yj e=Yj a ->forall w last v,reached Yz a Yit w ->Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywv w msg ->evaluate(Yit,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Y1N a last ev rec tail) ->YiK9 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Child.
refine(YiKV root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready _).
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YiEB input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
refine(YiKd root stack l a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r Nest X Arena Chain Me Flow _).
exact(YiL9 input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder D U P Site At Body Low Me Gap Ctx Journal Sender(Child d e At Eq)).
Qed.
End QcRQ.
Module QcRR.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QwQ QIP QdA QFl Qez QZ QU QD4 QcLZ Qxy QdU QkJ QaF QbE Qah Qpx QQ Qbz Qac Qai QJ Qab QH6 QcR5 QcR7 Q4h QcRQ Qsc QcQu QzS QeC QY QN Qkl QG Qp7 QdJ Qkh Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLB root stack tail l input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywv w msg ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Y1N a last ev rec tail.
Proof.
intros D start U P Root Rd Body Cut Nest X Arena Chain Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YXa w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4q w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
assert(Any:Yi4p w).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;auto 8. }
pose proof(proj1(Yi4t input ctxt s0 k lower a u w last e ev rec ex D U P Root Rd Body Cut Fr Gap Any Bank Run))as Bz.
destruct(Yi4r msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(YoH w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yl s m 32=panSem.Word ca)by(unfold Yl;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
pose proof(YiKh bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as Step.
destruct(YiAv bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_&_&_&_&_&High).
destruct(Yfq w ev rec(proj1(proj1 Bank)))as(q&Q&Low&Cap).
rewrite Sp in Q;injection Q as<-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
pose proof(proj1(YiKW a e e w last ev rec Fr Gap Bank Bz Above Quiet Words))as Cells.
refine(YiKZ a last ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells _).
refine(YiV a w last _ _ _ _ _ _ Pack _).
refine(YiV w s last _ _ _ _ _ _(Ypp w s _ _ _ _ _ _ Frame)_).
refine(YiV s z last _ _ _ _ _ _ Step _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
intros O R;split;[|intros;now rewrite(f_equal fst Data:memory last=memory z)].
refine(proj1(YgPk z last bs tx msg fence first Data _ _ O R)).
- now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w).
- now rewrite Bl,B,(f_equal be Frame:be s=be w).
Qed.
Lemma YiLC root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec) ->Yl a ev 168=Yl a msg 152 ->Yky a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb8 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) -> (forall d e,reached Yz a(YfG d)e ->Yj e=Yj a ->forall w last,reached Yz a Yit w ->Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywv w msg ->evaluate(Yit,w)=(None,last) ->Y1N a last ev rec tail) ->YiK9 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Normal.
refine(YiLA root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w last v Hit Live Launch Run[->|(ex& ->)].
- exact(Normal d e At Eq w last Hit Live Launch Run).
- exact(YiLB root stack tail l input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex D U P Site Hit Body Low Nest X Arena Chain Journal Live Launch Run).
Qed.
End QcRR.
Module QcRS.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgL QwQ Qbff QIP QdA Qez QZ Qhh QU QcLH QD4 Qxy QdU QkJ QaF Qaa Qao QbE Qah Qte Qsr Qpx QQ Qbz QcOQ Qac Qai QzQ QJ Qab QH6 QcR5 QcR6 QcR7 Q4h QcRR Qsc QcOR QcQu QzS QeC QY QN Qkl QG QF9 Qp7 QdJ Qkh Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLD input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywv w msg ->evaluate(Yit,w)=(None,mid) ->exists child z last rv,reached Yz a Yfj z/\ YY5 z ev rec child(n2w 2) /\YiW z(strlit "csnap"::YfT) /\ YZ z/\Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first z/\ Ywv z msg/\evaluate(Yfj,z)=(Some(panSem.Return rv),last) /\Yj mid=Yj last.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDi w mid ev rec(proj1 Mw)(proj2(YiAu w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDj w s msg Frame Seed Launch)as Start.
destruct(YXa s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4m s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4n input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhJ e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiKh bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiAv bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfq s ev rec(proj1(proj1(YhJ e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiKW a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj(YZA input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ pose proof(proj1(YYc input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
refine(conj Iz(conj Q(conj W(conj(YiKe z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YiV a w z _ _ _ _ _ _ Pack(YiV w s z _ _ _ _ _ _(Ypp w s _ _ _ _ _ _ Frame)Step)). }
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yl;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a Yfj z _ D Root Visit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yci s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
Lemma YiLE root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec) ->Yl a ev 168=Yl a msg 152 ->Yky a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb8 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) -> (forall d e,reached Yz a(YfG d)e ->Yj e=Yj a ->forall z child last rv,reached Yz a Yfj z ->YY5 z ev rec child(n2w 2) ->YiW z(strlit "csnap"::YfT) ->YZ z ->Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->Ywv z msg ->evaluate(Yfj,z)=(Some(panSem.Return rv),last) ->Y1N a last ev rec tail) ->YiK9 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Opened.
refine(YiLC root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w mid Hit Live Launch Run.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiLD input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Fr Gap Journal Live Launch Run)as(child&z&last&rv&Vis&Bind&Keys&Ga&Lz&Seed&Test&Exit).
exact(YiKY a last mid ev rec tail Exit(Opened d e At Eq z child last rv Vis Bind Keys Ga Lz Seed Test)).
Qed.
End QcRS.
Module QcRT.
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
Import QCT QgL QH1 QzY Qc2D Qc2E QJA QEk QdA QFl Qb3 Qro Qas QZ QT QcQ Qcf QcF QiS Qaa Qao QaG Qah QbJ QQ QbM Qac Qai Qzv Qaf QJ Qab QY QN Qdf QG Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:Qas.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YiLF input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->YsS pre entry bs tx msg fence first ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Yct bs tx msg fence first entry sender ->Ycj entry bs tx msg fence first recipient ->Ready final/\YsS pre final bs tx msg fence first.
Proof.
intros D start U P R Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhP0 pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQW pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yci entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(YghH input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(Yq2 pre entry p _ _ _ _ _ Prior(YwG entry p _ _ _ _ _ E))as Initial.
pose proof(YhP1 input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Rel.
refine(YhOx pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YhOv pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(Yhw(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(Yftx input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(Yq2 pre p t _ _ _ _ _ Initial(Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Section Start.
Context(bs pl rows n bo arr tx log:word 64).
Context(builder:Qas.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Lemma YiLG input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->Tables entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Yct bs tx msg fence first entry sender ->Ycj entry bs tx msg fence first recipient ->YsS entry final bs tx msg fence first.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(Id:Yn9 entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Init)))as Fields.
unfold Ygm;split;apply Fields;cbn[tx_rows List.In];tauto. }
exact(proj2(YiLF entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr cm sender recipient out D U P R(YwG entry entry _ _ _ _ _ eq_refl)Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh(conj Init Id)J From To A C)).
Qed.
End Start.
End QcRT.
Module QKq.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qbfc Qbfd QZ Qhh QT Qa2 QU Qc5 QQ Qm8 QzQ QJ Qab Qaj Qm4 QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiLH {F} root(start z t:state 64 F)m ev rec ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start Yfj z ->evaluate(Yfj,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yh guestFn_frame_open)en/\Yj en=Yj z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yjk entry cr ev rec(n2w 2)m/\ (forall a,~YKi cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
intros M Cm Kind Sc Ev Cur Reach Run.
destruct(YghA root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y5E en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbQB en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:YiW ready(strlit "csnap"::YfT))by(unfold YiW,Ya;rewrite L;exact Sc).
destruct(YghB root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Sp&O&S&A&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold Yjk.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yl entry cr j=Yl opened cr j).
{ intros j J;rewrite(Links j J);unfold Yl;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yl in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj _(conj Call End)).
intros a H;rewrite(Other a H);now rewrite W.
Qed.
End QKq.
Module QcRU.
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
Import QwQ QHh QHj QzY Qbg7 Qbg6 QdA QFl Qb3 Qez QZ Qhh QU QD4 Qan QaF Qaa QbK Qao Qbj Qah QQ QbM Qac Qai QzQ QJ Qab QH6 Q4h QcRT QKq QzS QY QN Qat Qkl QG QF9 Qae Qba Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLI input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log builder msg fence first m v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a Yfj z ->YY5 z ev rec m(n2w 2) ->YiW z(strlit "csnap"::YfT) ->YZ z ->Ytk a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->Ywv z msg ->evaluate(Yfj,z)=(Some(panSem.Return v),last) ->YsS z last bs tx msg fence first/\ (forall q,w2n rec<=w2n q ->memory last q=memory z q).
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena(Bank&_&_&Ix&_)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(YXa z bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(Yfq z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiLH Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoH z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact From|rewrite Yo by lia;lia]. }
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(Yfc z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ At DRun Call)).
split.
2:{ assert(Mode:YzI entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YgiQ input ctxt s0 k lower entry final child cr m out D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_&_&Keep&_).
intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,Yo in Hi by lia;lia]. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YiLG bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out D U P Entry Call TimeE Low Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
refine(Yq2 z entry last _ _ _ _ _ _(Yq2 entry final last _ _ _ _ _ Final(YgPk final last _ _ _ _ _ End _ _))).
- intros X R;split;[exact(proj1 Switch X(Ya4 z op _ _ _ _ _ E X R))|].
intros ptr len Part _ q Cell.
destruct R as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len Part)as(_&_&Roof).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YC in Cell;lia.
- rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End QcRU.
