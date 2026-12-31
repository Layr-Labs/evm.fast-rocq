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
Module QcPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT Qag QU Q2L Q2y Qfb QbZ Qwf QaF Qaa Qao QMP QMI Qn3 QKE QMj Q0A QaU QaY Qbm QQ Qbb Qbd QOz Qaj QX5 QcPk QN QkI Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiGR {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaB s ev rec ->evaluate(YRs,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5m,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAa s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAc s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)(w2n nbytes) /\evaluate(YSF,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAb x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAd x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YaB u ev rec).
{ apply(Ydz0 s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaZ r)by(destruct r;exact Good||exact Logic.I).
destruct(Y8N u ev rec Fr Gap Lu)as(Cls&_&_&Apart&_).
pose proof(Yf8X YSF u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(Ydz1 s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold Yj;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n Yy)with scratchStart in Fit.
destruct Fr as(_&HiEv&_);change(w2n ev+280<=2965299200)in HiEv.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiGS {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaB s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVD s nbytes Arg)in Run.
destruct(Y8N s ev rec Fr Gap(conj Stack(conj Bank Packet)))as(Cls&_&_&Apart&_).
change(evaluate(Seq(push_charge nbytes)YRs,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(Y09(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+exact(Yf8X _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Good).
- pose proof(Y09(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(Yf8X _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yh8 s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(YiGR u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem YiGT {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaB s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtP b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybti b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(YiGS en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(Yey u t ev rec End Next)|unfold Yj;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.
Theorem YiGU {F}(s t:state 64 F)ev rec hp b:95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(YiGL s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiGT b(YaY s(n2w b))z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End QcPl.
Module QcPm.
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
Import QZ QlQ QaF QaG QfJ QQ QbF Qbd Qb9 QJ QN QG QkI.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbZ Qwf Qao FrameIterationWork Qab Qfd QeR.
Import QX5 QcPl QcPk QOG Qad Qbay Q8S Qfb.
Local Opaque Yxl YcP.
Theorem YiGV input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8)hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Ye5 a op ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->YaB a ev rec ->FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(Yz,a)=(None,out) ->YdL a out ev rec/\Yj out ev 112=Yj a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS a ev rec Sx)as Low.
assert(B:YqV(w2n op)=true ->YdL a out ev rec)by(intro Test;exact(Ye1V a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(Yhxp a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(YiGU a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(YiGQ a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(Yhxq input ctxt s0 k a out root stack ev rec tail op D Site(or_introl LoadOp)Fetch M N Sx Call).
- exact(Yhxq input ctxt s0 k a out root stack ev rec tail op D Site(or_intror Jump)Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(YiGP ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(YgUg a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other&Active&Test)].
+exact(Yfdw a out ev rec op E Fetch M Fe Gap Sx Call).
+unfold YE in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg1p a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End QcPm.
Module QcPn.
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
Import Qct QdZ Qar QgW QaQ QVA Qbi Qau Qae.
Open Scope N_scope.
Lemma YiGW(owns:word 64->N->Prop)key:aligned 3 key ->Yca 20 owns key ->forall j,j=0 \/j=8 \/j=16 ->exists b n,owns b n/\w2n b<=w2n key+j/\w2n key+j+8<=w2n b+n.
Proof.
intros Al(Size&Cover)j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _(ex_intro _ j(conj Small eq_refl)))as(b&n&O&Fit).
unfold YA in Fit;rewrite(Yov key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.
  Lemma Y5Q {F}(s:state 64 F)bs tx msg fence first owns key:YZ s bs tx msg fence first owns ->aligned 3 key ->w2n msg+176<=w2n key ->Yca 20 owns key ->Yci s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(YiGW owns key Al Cover 0(or_introl eq_refl))as(b0&n0&O0&L0&H0).
destruct(YiGW owns key Al Cover 8(or_intror(or_introl eq_refl)))as(b1&n1&O1&L1&H1).
destruct(YiGW owns key Al Cover 16(or_intror(or_intror eq_refl)))as(b2&n2&O2&L2&H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key/\len=24);split;[|right;auto].
apply(Yf0N s bs tx msg fence first owns(fun b len=>b=key/\len=24)R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k(-> & ->)Seg.
destruct(proj1 G r I)as((Base&_&Wide&Contents) &Away).
pose proof(YcF s hp _ _ _ _ Contents Base Wide c k Seg)as(_&Size&_).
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
End QcPn.
Module Qjp.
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
Import QcPn Qk0 QdZ QaQ Qni QZ Qao Qaa.
Open Scope N_scope.
Definition Yjv {F}(head:state 64 F)msg owns:=forall key,Yj head msg 32=panSem.Word key ->Yca 20 owns key.
  Definition YiGX {F}(head x:state 64 F)bs msg ev:=exists pm key,Yj x ev 112=panSem.Word pm/\Yj x pm 32=panSem.Word key/\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\ (YcL bs key \/Yj head msg 32=panSem.Word key/\aligned 3 key/\w2n msg+176<=w2n key).
Lemma YuT {F}(head x:state 64 F)bs tx msg fence first ev owns:Yjv head msg owns ->YZ x bs tx msg fence first owns ->YiGX head x bs msg ev ->YjH bs tx msg fence first x ev.
Proof.
intros Root R(pm&key&Link&Field&Place&Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At&Al&Low)];[now left|right].
exact(Y5Q x bs tx msg fence first owns key R Al Low(Root key At)).
Qed.
Lemma YiGY {F}(head x:state 64 F)bs msg ev pm parent:YH parent ->Yj x ev 112=panSem.Word pm ->Yj x pm 32=panSem.Word(parent+n2w 240)%w ->w2n ev+280<=w2n(pm+n2w 32)%w ->YiGX head x bs msg ev.
Proof.
intros(Low&High&_)Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240/\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End Qjp.
Module QcPo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qbbq QZ Qgi Qhv Qaa QbF QjP Qk0 Qjp QiA Qru.
Open Scope N_scope.
Local Opaque evaluate.
Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
  Definition YiGZ(s:S) (frames:list(word 64*word 64)) :=forall prefix p r rest,frames=List.app prefix((p,r)::rest) ->YiGX head s bs msg p \/YtK s p r rest.
Lemma YiGa s p r rest:YiGZ s((p,r)::rest) <-> (YiGX head s bs msg p \/YtK s p r rest) /\YiGZ s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All((p,r)::pre));cbn;now rewrite<-E.
- intros(H&T) [|a pre]q u xs E;cbn in E.
+injection E as<- <- <-;exact H.
+injection E as _ E;exact(T pre q u xs E).
Qed.
Lemma YiGb(s t:S)ev rec tail root stack tx fence first:nested_frames root stack((ev,rec)::tail) ->Yd9 s t ev rec ->Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 -> (forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0A bs tx msg fence first s p r) ->YiGZ s((ev,rec)::tail) ->YiGZ t((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(YqF _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->forall i,List.In i YayC ->Yj t u i=Yj s u i)by(intros q u I i W;exact(Obs _(Links(q,u)I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(YgWY _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in A;rewrite Yo in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u[Eq|I];[injection Eq as<- <-;lia|].
pose proof(proj1(Ymt _ _ _ _ _ N q u I)).
pose proof(YgWY _ _ _ N q u(or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:Yj t p 112=Yj s p 112).
{ destruct I as[Eq|J];[injection Eq as<- <-;exact Active|].
destruct(Ymt _ _ _ _ _ N p r J)as(B&_&Roof&_).
pose proof(YgWY _ _ _ N p r(or_intror J)).
change scratchEnd with 2965299200 in Roof.
apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old pre p r rest E)as[(pm&k&A&B&Place&Src)|[(Tag&Ptr)|(q&u&m&pm&J&Tag&Slot&Ptr&Gap&Same)]].
- left;exists pm,k;rewrite Field;refine(conj A(conj _(conj Place Src))).
destruct Place as[->|G];[now rewrite Root|].
unfold Yj;rewrite High by lia;exact B.
- right;left;rewrite Field, (Keep p r I)by(cbn;tauto).
rewrite(Keep p r I 40)by(cbn;tauto);auto.
- assert(J0:List.In(q,u)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now right).
destruct(Keys q u J0 Tag m Slot)as(k&_&Bound&_).
pose proof(Above q u J0).
right;right;exists q,u,m,pm.
rewrite Field, (Keep q u J0 16), (Keep q u J0 40)by(cbn;tauto).
refine(conj J(conj Tag(conj Slot(conj Ptr(conj Gap _))))).
unfold Yj;rewrite !High by lia;exact Same.
Qed.
Lemma YiGc(s:S)ev rec tail child top cm pm:YiGZ s((ev,rec)::tail) ->Yj s child 112=panSem.Word cm ->Yj s ev 112=panSem.Word pm ->Yj s cm 32=Yj s pm 32 ->w2n child+280<=w2n(cm+n2w 32)%w ->YiGZ s((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply YiGa;split;[|exact Frames].
destruct(proj1(proj1(YiGa s ev rec tail)Frames))as[(p&k&A&B&_&Src)|[(Tag&Ptr)|(q&r&m&p&I&Tag&Slot&Ptr&_&Same)]].
- rewrite Parent in A;injection A as<-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as<-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End QcPo.
Module Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgi QbR QaG QbF QjP Qk0 QcPo Qjp Qb4 Qa3.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
Definition Ypo(s:S):=forall ev rec tail,YaI s ev rec tail ->YiGZ head bs msg s((ev,rec)::tail).
Lemma YiGd:Yn2 head -> (forall ev,YE head ev ->Yj head ev 112=panSem.Word msg) -> (exists key,Yj head msg 32=panSem.Word key/\aligned 3 key=true/\w2n msg+176<=w2n key) ->Ypo head.
Proof.
intros(e&r&E&R&Tag)Pointer(key&Cell&A&Floor)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(Ymq _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply YiGa;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros[|i pre]p q rest Bad;discriminate Bad.
Qed.
Lemma YuU(s:S)ev rec tail:Ypo s ->YaI s ev rec tail ->~YtK s ev rec tail ->YiGX head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(YiGa head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.
Lemma YiGe(s:S)ev rec tail:YaI s ev rec tail ->YiGZ head bs msg s((ev,rec)::tail) ->Ypo s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma YiGf(s t:S)ev rec tail root stack tx fence first:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yd9 s t ev rec ->Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->You bs tx msg fence first s ->Ypo s ->YiGZ head bs msg t((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(YiGb head bs msg s t ev rec tail root stack tx fence first N O A M(Keys ev rec tail C)(Old ev rec tail C)).
Qed.
Lemma YiGg(s t:S)child top ev rec tail root stack tx fence first:YaI s child top((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YaI t ev rec tail ->Yd9 s t ev rec ->Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->You bs tx msg fence first s ->Ypo s ->Ypo t.
Proof.
intros C N Ct O A M Keys Old.
apply(YiGe t ev rec tail Ct).
exact(YiGb head bs msg s t ev rec tail root stack tx fence first N O A M(fun p r I=>Keys child top _ C p r(or_intror I)) (proj2(proj1(YiGa head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End Qj1.
Module QcPp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qve Qbdo QDI QZZ Qbft QAB QbdV QcM QZ Qgi Qhv QbR QaG QbF QJ QjP QcPo Qj1 Qa3 QiA.
Open Scope N_scope.
Local Opaque evaluate.
Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(Ypo head bs msg).
Local Abbreviation Keys:=(You bs tx msg fence first).
Lemma YiGh(start s t:S)child top parent prev tail:YbX start s ->YaI s child top((parent,prev)::tail) ->YE t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yd9 s t parent prev ->Yj t parent 112=Yj s parent 112 ->Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
intros Act Cur Obs Ptr Cell Old Targets.
refine(YiGg head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(Yqp s t parent prev _ _ More(proj1(YqF _ _ _ _ _ Sub))Obs).
Qed.
Lemma YiGi(start s t:S):YbX start s -> (forall ev rec,YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YE t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yd9 s t ev rec/\Yj t ev 112=Yj s ev 112) ->Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&rec&tail&root&stack& ((Act&Cur&_) &_) &Nest&Ch&_)Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A&C&Obs&Ptr).
apply(YiGe head bs msg t ev rec tail).
- exact(conj A(conj C(Yqp s t ev rec _ _ Ch(proj1(YqF _ _ _ _ _ Nest))Obs))).
- exact(YiGf head bs msg s t ev rec tail root stack tx fence first(conj Act(conj Cur Ch))Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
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
Import QcM QZ Qfb QbZ QaF Qaa Qcn FrameIterationWork Qa5 QbU QaG Qcs Qbr QaR QQ QaI QbF Qb8 Qac QaA Qb9 Qlk QJ Qab Qaj QjP QcPm Qj1 QcPp QY QaQ QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qam QjO Qk8.
Definition YiGj {F}(x y u:state 64 F)j pc:= ~YbE(dec_clock x)y j/\ eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ y=Ykr(dec_clock x)u pc.
Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Ypo head bs msg).
Definition YiGk:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x ->T x ->T y/\Yj y msg 32=Yj x msg 32.
Definition YiGl:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x ->T x -> (YbE(dec_clock x)y j \/ (exists pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YiGj x y u j pc/\reached driver head Yz a/\ reached QG.entry_call start Yz a/\ eval a Yar=Some(ValWord(w2w op)) /\ ~Ye5 a op/\ evaluate(Yz,a)=(None,u) /\ Yl y=Yl u)) ->T y/\Yj y msg 32=Yj x msg 32.
End Driver.
Theorem YiGm input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->YiGl start head cut bs tx msg fence first Live ->YiGk start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YlL _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&byte&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(Yka _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
set(a:=Ybg(YaX(dec_clock x))pc)in*.
destruct(classic(Ye5 a byte))as[Test|No].
2:{ assert(Path:YiGj x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(YbMP(dec_clock x)y(proj1 Mi)Run)as[(mid&fin&Sel&Done&Fm&FinRun& ->)|(q&v&Q&E&Y)].
- exfalso;apply NC.
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as<-;fold a in E;rewrite Call in E;injection E as<-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns&hp&old&fresh&warm&H&Al&Hi&_&_&_&Msg&Bound&_).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yey x a ev rec eq_refl LiveX)as Entry.
destruct(YiGV input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)as((EndStack&Obs) &Ptr).
destruct(YGE a u ev rec hp byte Test Fetch Mi Fr(YcS a ev rec Entry)Gap(proj1 Entry)H Hi Call)as(_&_&Keep).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
refine(YiGi head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YE in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yey u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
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
Import QZ6 QbFb QbFa QbED QLH QyS Q8R Q9v QZ Qag Qd3 QlQ Qfb QbZ QaF Qaa Qao QlY Qaz0 QyM QfJ QQ Qbd Qac QJ QcKN QX5 QaQ QN QG QkI Qay Qbx Qgb QUS QbEE.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Import ListNotations.
Import HostMemory.
Lemma YiGn {F}(s:state 64 F)ev rec a:YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n a+8<=scratchStart ->YmL ev rec a/\Ye3 ev rec a/\cellP s ev rec a(memory s a).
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
Lemma YiGo input ctxt s0 k s t ev rec(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(w2w op)) ->Yi0W op ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YZ s bs tx msg fence first owns ->w2n(YD bs)+64<=w2n tx ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\Yj t ev 112=Yj s ev 112/\Yj t msg 32=Yj s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&Bs&_)End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(YcS s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y8N s ev rec Fr Gap Live)as(Class&Hand&Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply Yo;pose proof(w2n_lt hp);lia).
destruct(YiGn s ev rec key Fr Gap Live ltac:(lia))as(Ck&Hk&Lk).
change(eval s Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(Y7G input ctxt s0 k s D Site)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
destruct Ar as[A|A].
+assert(C:YfHG(w2w op)=true/\Y1X(w2w op)=true).
{ change(YfHG(n2w(w2n op))=true/\Y1X(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YUT input ctxt s0 k s t ev rec _ D Site(proj2 C)Fetch M Fr Gap Live Call)|split].
*exact(YfRs input ctxt s0 k s t ev rec addr ws _ D Site(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfRs input ctxt s0 k s t ev rec key ws _ D Site(proj1 C)Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
+destruct(YfZ4 _ A)as(C&Pr).
split;[exact(YUT input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
*exact(YfYv input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfYv input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
- rewrite B64 in Fetch.
split;[exact(YUT input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call)|split].
+exact(YfLF start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfLF start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia)ltac:(right;lia)Lk Call).
- rewrite B92 in Fetch.
split;[exact(YfS0 input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+exact(YfS4 input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+destruct(YLx input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0084.QbEE.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y8P input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
apply(W key);[unfold YUK;lia|lia].
Qed.
End QcPr.
Module QcPs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcM QZ QbZ QaF Qcn FrameIterationWork Qa5 QbU QaG Qbr QaR QQ QaI QbF QaA Qb9 QJ Qab Qaj QjP Qj1 QcPp QaQ QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcPq QcPr QcKN Qao Qah Qb3 Qay.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Ypo head bs msg).
Definition YiGp(other:S->word 8->Prop) :=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x ->T x -> (YbE(dec_clock x)y j \/ (exists pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YiGj x y u j pc/\reached driver head Yz a/\ reached QG.entry_call start Yz a/\ eval a Yar=Some(ValWord(w2w op)) /\ other a op/\ evaluate(Yz,a)=(None,u) /\ Yl y=Yl u)) ->T y/\Yj y msg 32=Yj x msg 32.
End Driver.
Definition YiGq {F}(a:state 64 F)(op:word 8):= ~Ye5 a op/\ ~Yi0W op.
Theorem YiGr input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n tx -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->YiGp start head cut bs tx msg fence first Live YiGq ->YiGk start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YiGm input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybg(YaX(dec_clock x))pc)in*.
destruct(classic(Yi0W byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yey x a ev rec eq_refl LiveX)as Entry.
destruct(YiGo input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry(Ya3 x a bs tx msg fence first eq_refl owns Rt)Bound Call)as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(YiGi head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YE in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yey u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.
End QcPs.
Module QcPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgi Qhv QbR Qkt QqA QbF QjP QcPo Qjp Qj1 Qa3 QiA.
Open Scope N_scope.
Local Opaque evaluate.
Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
  Definition child_address(t:S)ev child fresh:= (Yj t fresh 16=panSem.Word(n2w 2) /\Yj t child 112=Yj t fresh 40) \/exists cm,Yj t child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\ (Yj t cm 32=panSem.Word(ev+n2w 240)%w \/exists pm,Yj t ev 112=panSem.Word pm/\Yj t cm 32=Yj t pm 32).
Lemma YiGs(start a u:S)lower ev rec tail root stack:YaI a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YWx start a a u ev rec tail lower ->Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 -> (forall child fresh,YaI u child fresh((ev,rec)::tail) ->child_address u ev child fresh) ->You bs tx msg fence first a ->Ypo head bs msg a ->Ypo head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(YqF _ _ _ _ _ N))as Links.
assert(More:Yd9 a u ev rec ->YiGZ head bs msg u((ev,rec)::tail)).
{ intro Obs;exact(YiGf head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out&Obs) &_)|(Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_)].
- pose proof(proj1 Out)as(E&R&_).
apply(YiGe head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(Yqp a u ev rec _ _(proj2(proj2 C))Links Obs))).
- pose proof(Yqp a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaI u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(YiGe head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm&Site&Gap& [Mask|(pm&Parent&Copy)])].
+apply YiGa;split;[right;now left|exact(More Obs)].
+apply YiGa;split;[left|exact(More Obs)].
exact(YiGY head u bs msg child cm ev(proj1(proj1(YaM _ _ _ N)))Site Mask Gap).
+exact(YiGc head bs msg u ev rec tail child fresh cm pm(More Obs)Site Parent Copy Gap).
Qed.
End Published.
End QcPt.
Module QcPu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgi Qhv QbR Qkt QqA QbF QjP QcPo Qj1 Qa3 QiA.
Open Scope N_scope.
Local Opaque evaluate.
Import QbOP Qbbq QU Qk0 Qaa QJ QcNY QaG QcPt.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiGt {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/exists pm,Yj a ev 112=panSem.Word pm/\Yj a pm 32=panSem.Word recipient).
Import QaQ Qad Qao.
Lemma YiGu(head:S)bs tx msg fence first ev: (exists owns,YZ head bs tx msg fence first owns) ->Qao.YH ev ->Yfxz ev(msg+n2w 32)%w.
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
Lemma YiGv(head a u:S)bs tx msg fence first ev rec tail root stack child fresh op:YaI a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yd9 a u ev rec ->Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->You bs tx msg fence first a ->Ypo head bs msg a ->YE u child ->YiAW a u op ->(exists owns,YZ a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active(en&mid&ch&cm&At&Run&Exit&Act&Link&Above&Args&Supply) (owns&Rt).
unfold YE in Act;rewrite Active in Act;injection Act as<-.
assert(Bound:forall pm,Yj a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(YiGa head bs msg a ev rec tail)(Targets ev rec tail C)))as[(q&key&Eq&_&Place&_)|Saved].
- rewrite Parent in Eq;injection Eq as<-;exact Place.
- destruct(YuJ a bs tx msg fence first ev rec tail C Old Saved)as(q&key&Eq&_&_&Place).
rewrite Parent in Eq;injection Eq as<-;exact Place. }
assert(Keep:forall z:S,Yd9 a z ev rec ->forall pm,Yj a ev 112=panSem.Word pm -> (Yj a ev 112=panSem.Word msg ->Yj z msg 32=Yj a msg 32) ->Yj z pm 32=Yj a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(YgWY _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in High;rewrite Yo in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YiGu a bs tx msg fence first ev(ex_intro _ owns Rt) (proj1(proj1(YaM _ _ _ N))))as Safe.
destruct(Supply ev rec(proj1 C)(proj1(proj2 C)))as(Watch&ParentSlot&Quiet&Paid).
assert(Actual:YiGt a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm&Parent&Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(YaM _ _ _ N)))as(_&Limit&_).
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
  Lemma YiGw(head start a u:S)bs tx msg fence first lower ev rec tail root stack op:YaI a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YWx start a a u ev rec tail lower/\YiAX a u op ->Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 -> (exists owns,YZ a bs tx msg fence first owns) ->You bs tx msg fence first a ->Ypo head bs msg a ->Ypo head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(YiGs head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New&_)];auto.
- intros child fresh Next.
destruct Cases as[((Ex&Obs) &_)|(New&Kind)].
+destruct Next as(A&B&Ch).
destruct(proj1 Ex)as(Act&Cur&_).
unfold YE in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(Yqp a u ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Old.
pose proof(Ymq _ _ _ _ Old _ Ch)as E.
apply(f_equal(@List.length _))in E;cbn in E;lia.
+specialize(Kind fresh(proj1(proj2 Next))).
destruct(classic(Yj u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(YiGv head a u bs tx msg fence first ev rec tail root stack child fresh op C N(proj1 New)Ptr Root Keys Targets(proj1 Next) (proj2(proj2 Kind)NC)Address). }
destruct(proj1 Kind Tag)as(_&ch&cr&m&key&Act&Cur&_&Link&Slot&_).
destruct Next as(A&B&_);unfold YE in Act.
rewrite A in Act;injection Act as<-.
rewrite B in Cur;injection Cur as<-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End QcPu.
Module QcPv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QgG QZ QmF Qaw QlQ Qfb QbZ Qan QaF Qaa Qao QbI Qoc Qm8 QQ Qoe QmL QdO Qir Qac QJ QcKO QX5 QaQ QN QG QkT QmS Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiGx input ctxt s0 k a u v ev rec bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ym8 a v ->eval a Yar=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->Y7 a ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a bs tx msg fence first owns ->w2n YG<=w2n bs ->YdL a u ev rec/\Yj u ev 112=Yj a ev 112/\Yj u msg 32=Yj a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_)S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YcS a ev rec L)as Lo.
pose proof(YT4 start a M(Yab guestAst _ s0 D)Site)as ReadyK.
split;[exact(proj1(Yi0a input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(YgDX input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)as(_&_&Keep).
apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Y8N a ev rec Fr Gap L)as(C&H&P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in*.
assert(O:w2n x=w2n ev+112)by(unfold x;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(YfW0 input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(Yvr a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(YfNl input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfNl input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfNT input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+exact(YfTV input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(YfLa a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(YfN5 input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold Ymu;cbn[YSv List.In]in I;lia.
- destruct(Ye25 a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfMh a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+exact(YfMX a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcPv.
Module QcPw.
Import QcPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG Qb3 QZ Qaw QlQ QbZ Qan QaF FrameIterationWork Qa5 Qao QbU QaG QbI Qah Qcs QQ QaI QbF Qai Qcj QJ Qab Qaj QcPs QcPv Qj1 QcPp QY QaQ QN QG Qay Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiGy input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop) (before after:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start cut ->YB QG.entry_call start cut -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) -> (forall x a u ev rec op owns,Live x ->Yl a=Yl x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->before a op ->~after a op ->evaluate(Yz,a)=(None,u) ->Y7 a ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a bs tx msg fence first owns ->YdL a u ev rec/\Yj u ev 112=Yj a ev 112/\Yj u msg 32=Yj a msg 32) ->YiGp start head cut bs tx msg fence first Live after ->YiGp start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybg(YaX(dec_clock x))pc)in*.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yey x a ev rec eq_refl LiveX)as Entry.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:Y7 a)by exact(Yma start x Yb7 cut M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap(Ya3 x a bs tx msg fence first eq_refl owns Rt))as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(YiGi head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YE in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yey u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.
Definition YiGz {F}(a:state 64 F)(op:word 8):=YiGq a op/\ ~Ym8 a(w2n op).
Theorem YiH0 input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->w2n(YD bs)+64<=w2n tx ->w2n YG<=w2n bs -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->YiGp start head cut bs tx msg fence first Live YiGz ->YiGk start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(YiGr input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(YiGy input ctxt s0 k head cut bs tx msg fence first Live YiGq YiGz D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YiGx input ctxt s0 k a u(w2n op)ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End QcPw.
Module QcPx.
Import QcPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qe5 Qg6 Qan FrameIterationWork QbU QaG QaI Qai QJ Qna Qqg QcPs QcPw QaQ QN QG Qay QkT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiH1 {F}(a:state 64 F)(op:word 8):=YiGq a op/\ List.In(w2n op)YfP.
Lemma YiH2 {F}(a:state 64 F)(op:word 8):YiGz a op -> (List.In(w2n op)YgAY ->Yem a/\forall ev,YE a ev ->YL5(memory a)ev=true) ->YiH1 a op.
Proof.
intros(Prev&No)Ranges;split;[exact Prev|].
destruct Prev as(P&Other).
assert(N:~Yk0 op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
destruct(YgAk a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgAY in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.
Theorem YiH3 input ctxt s0 k head lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YD bs)+64<=w2n tx ->w2n YG<=w2n bs -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->YkM head lower Live ->YiGp start head(lower+1)bs tx msg fence first(payment_history Live head)YiH1 ->YiGk start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(YiH0 input ctxt s0 k head(lower+1)bs tx msg fence first(payment_history Live head)D At U P Bound Low(fun x H=>Heap x(proj1 H))_).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybg(YaX(dec_clock x))pc)in*.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _(conj Call End))))).
apply(YiH2 a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YHi start a x(evaluate_decls_functions _ guestAst s0 D)Site eq_refl(Meter x Past On ltac:(lia) (proj2 Lx)a byte eq_refl Here Fetch(or_introl Range))).
Qed.
End QcPx.
Module QcPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSE QsC Qg8 BBCopy QcM QZ QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QbI QaJ QSl Qcs Qbr QaR QaI QjO Qai QaA QJ Qd7 QcPM QN QCO QG Qap QnO QfO QlX Qsm Qq3 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiH4 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=244 \/w2n op=250) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Core)head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(Yi6S _ _(Yi7o _ _(YiB0 _ _(YiB2 _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(YiFE input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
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
Import Qg8 BBCopy Qab QcM QZ QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QbI Qah Qbr QaR QQ QbO QaI QjO Qac Qai QaA QJ QY QN QCO QG Qap Qas.
Import QcOU QcOW QiK QBa QcNW QcOa QcOb QcOe Qkt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiH5 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiD5 input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(YiD8 input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
intros(_&h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yj e ev 112=Yj a ev 112)by(unfold Yj;now rewrite Mem).
rewrite Ptr.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAT a u anchor ->Ywk w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiAS anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Start:YiD2 true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDF true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDI true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(YiDM true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End QcPz.
Module QcQ0.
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
Import Qhr QZ QT Qja QCD Qfb QbZ Qan QaF Qaa Qao QaG QbI Qah QyX QyM Qtp QcK7 QQ QbO Qac QJ QSI QTt QY QN QG Qay Qbx QcK6 Qab QoW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiH6 input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaB s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->YxL lower s ev rec -> (forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->YhzT s h ev rec lower watch) ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Low Below Memory Extra.
pose proof St as((A0&_) &_).
unfold YE in E0,A0;rewrite A0 in E0;injection E0 as<-.
pose proof(Yhze input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
destruct(YWl s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(YhyZ Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:YhzO s ev rec watch h).
{ split;[exact(YhE s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(YkZ input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YwT s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
destruct(YhzU s h z ev rec kb bs lower r watch(or_intror Below)ltac:(lia)ltac:(lia) (Extra h At E)Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)Live Body Flow ltac:(lia))as(((Stack&Obs) &Bz) &Slot).
exact(YY5 z ev rec _ _ Below Stack Slot).
Qed.
Theorem YiH7 input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaB s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->YxL lower s ev rec ->Yhzg lower s ev rec msg ->Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Sponge Memory Cells.
pose proof St as((A0&_) &_).
unfold YE in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhyP s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(Yhzh input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp&_&_&_&_&_&_&_&_&_&Size&First&_).
refine(YiH6 input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(YcS s ev rec St)|].
exact(conj Gap(conj(proj1 St)L)).
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QdI QcJz QeK QlS Qar.
Theorem YiH8 input ctxt s0 k(s t:S)ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaB s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YxL lower s ev rec ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeP s p base len ->forall watch,YA base len watch ->Yhzf lower s ev rec watch ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L(X&Rt&All)Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own&Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(YiH6 input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory(Yhzi input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(YcS s ev rec St)|exact(conj Gap(conj(proj1 St)L))].
- unfold YA in Cell;lia.
- destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YA in Cell;lia.
Qed.
End QcQ0.
Module QqM.
Import Qjx QcKF QlL QcKU QcL3 QeK QcL6 Q6n QhE Qcu QcLJ QcOw QcPG QcPI QcPO QSI QcPR QcPQ QcPN QcPM QlX QsC QTt QcPU QcL5 Qb3 Qac QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qeb Qg8 Qeu BBCopy QcM QZ QcPV Qaw QbZ QaF FrameIterationWork Qa5 Q5P QbU QbR QaG Qah Qcs Qkt Qbr QaR QQ QaI QbF Qh3 Qai Qcj QaA Qaf Qaq QJ Qab QcPe Qna QjP QcKJ QpE Qqg Qq1 Qd7 Qrz Qk0 QcPs QcPo QcPq Qjp Qj1 QcPp QcPu QcPx QY QN QG Qap QrG Qas.
Import QcPy QcPF Qht QcPz QiK QSI QcPU Qdw QaL QaE Qan QcL0 QcKk QdU QcKi QcKC QcQ0 QoW QcKR QcNk QcNb Qhr Qji.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiH9(head x y:S)bs msg:Yl y=Yl x ->Ypo head bs msg x ->Ypo head bs msg y.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(YhJ y x _ _ _(eq_sym Mem)Ch)as Sp.
specialize(Keep ev rec tail(conj A(conj B Sp))).
unfold YiGZ,YiGX,YtK,Yj;now rewrite Mem.
Qed.
Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiHA rp rs rn ro ra rl rg:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x ->Ypo head bs msg x -> (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YiGj x y u j pc ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->YiH1 a op ->evaluate(Yz,a)=(None,u) ->forall ev rec tail,YaI x ev rec tail -> (w2n op=85 ->Yi2P a bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail)) /\ (Ycx a bs tx msg fence first((ev,rec)::tail) ->Yhzu a msg((ev,rec)::tail)))).
End Duties.
Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yam a bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ YmJ bs pl rows n bo arr tx log builder msg fence first a/\ Yme a/\Yaw a/\YbC a log.
Theorem YiHB input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Ym4 start(cut+1) ->Yrk start(cut+1) ->YB1 start(cut+1) ->YAV start(cut+1) ->YiBT start(cut+1) ->payment_rejected start(cut+1) ->YkM head cut Live -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut+1<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns/\Yjv head msg owns) ->YiHA start head(cut+1)bs tx msg fence first(payment_history Live head)rp rs rn ro ra rl rg ->Yi0v start head(cut+1)bs rp rs rn ro ra tx rl rg msg fence first(fun x=>payment_history Live head x/\You bs tx msg fence first x/\Ypo head bs msg x) ->Yi2r start head(cut+1)bs tx msg fence first Live(fun x=>You bs tx msg fence first x/\Ypo head bs msg x) ->YiGp start head(cut+1)bs tx msg fence first(payment_history(packet_live Live start bs tx msg fence first)head)YiH1.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps x y j Past On Run Next((Hx&Full&Stack&Own&Order) &Hpx) ((Hy&_) &Hpy)Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(Yi2o Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(Yi2o Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc&u&b&Path&Here&Site&Fetch&WriterTest&Body&Frame)].
{ destruct(YiFZ input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)as(child&rec&parent&prev&rest&Chain&Active&Cur&Obs&Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))].
exact(YiGh head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur Obs Ptr(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))Keys Targets). }
set(a:=Ybg(YaX(dec_clock x))pc)in*.
pose proof Path as(NC&Pc&End).
pose proof WriterTest as((No&_) &Writer).
pose proof(YCu(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:Y7 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec(or_introl eq_refl))as Packet.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yey x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in*;lia).
destruct(RootAt x Past On TimeX(proj1 Lx)a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x(proj1 Lx))as(owns&RuntimeAtX&RootQuery).
assert(Watch:YPz a(w2n b) ->qbb a ev rec u/\(~List.In(w2n b)YnS ->Yj u ev 112=Yj a ev 112)).
{ intro Light;exact(YiGG input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:YPz a(w2n b) \/(~YPz a(w2n b) /\List.In(w2n b)YoZ)).
{ destruct(classic(YPz a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)YoZ))as[I|Not];[exact I|].
destruct(YiG6 a _ Writer Heavy Not)as(Range&Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(YHi start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror Range)))). }
assert(Fields:Yj u ev 112=Yj x ev 112/\Yj u msg 32=Yj x msg 32).
{ destruct(classic(List.In(w2n b)YnS))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
assert(Fa:eval a Yar=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(YiFY input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer&Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec(w2n b)60)as[CopyOp|OtherCopy].
{ assert(Copy:Yem a).
{ exact(proj1(YHi start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_introl CopyOp))))). }
assert(Fa:eval a Yar=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(YiBP input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec(w2n b)84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a Yar=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(Yho start x bs tx msg fence first Full Stack Own)as(Resv&_).
assert(Ra:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg&Rt&All).
exists reg;split;[exact(Ya3 x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX(conj Lx(conj Keys Targets))a u eq_refl Site Fa Body ltac:(rewrite End in Cut;exact Cut)ev rec tail Chain Ra)as(Cache&_).
pose proof ActWarm as(e&r&aa&ak&_&_&_&Link).
pose proof(proj1(proj1 Link))as Event;unfold YE in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as<-.
destruct(Yi2Y input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak D Site(proj2 Link)Cache)as(Head&CacheGap).
exact(Yi0o input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut)Head CacheGap). }
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(YuT head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuU head bs msg x ev rec tail Targets Chain Missing). }
pose proof(Yo5 bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YXS x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)as(_&Links&W1&W2).
pose proof(YjQ input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec(w2n b)85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yar=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi21 input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(YfD bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)FloorR LeftJ RightJ(Yi2S input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks(YfD bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(YiH7 input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first D Site Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm FloorR Cells(Yhzn input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;rewrite End in Cut;exact Cut) (Yi1r input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (Yi20 start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(YiFT input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(YiFP input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(YiFI input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(YiFD msg 32 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(Ya3 x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(YiF3 input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:YhyN a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:YiF0 a(w2n b)ev lower msg).
{ refine(YiF4 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfD bs tx msg fence first x a ev eq_refl Target)Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:YiFU a(w2n b)ev rec msg).
{ intros h AtH En.
exact(YiF7 input ctxt s0 k lower a u h(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut)ValueCall(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfD bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(YiF2 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfD bs tx msg fence first x a ev eq_refl Target)Root(YiFL input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiFR input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiFV input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec(w2n b)255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yar=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:Yi3O a ev msg).
{ destruct Fields255 as(rt&stk&rest&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&c&d&Bal&_).
exact(Yi2e x a ev msg rec eq_refl Packet(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(Yi3P input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut)CallLayout Links(YfD bs tx msg fence first x a ev eq_refl Target)Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold YPz,YoZ in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(YiDv input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena bs rp rs rn ro ra tx rl rg msg fence first ActWarm(proj1(proj2(proj2 CallLayout))) (YfD bs tx msg fence first x a ev eq_refl Target)Links Jname FloorR). }
exact(YiB8 input ctxt s0 k lower a u ev rec(w2n b)bs rp rs rn ro ra tx rl rg msg fence first D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a Yar=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(Yhyb input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first(msg+n2w 32)%w D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap(or_intror eq_refl)). }
destruct Classify as[Light|(_&LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(YiH4 input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+exact(YiF3 input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112(or_introl(conj eq_refl eq_refl))).
+refine(YiH5 input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold YoZ in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:Yem a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(YHi start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(Yi2c start a u ev rec l(w2n b)bs tx msg fence first owns M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Buf Arena Copy Body(Ya3 x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer&Field).
exact(conj Pointer(Field(Yi2d x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr&Msg).
split;[|unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact Msg].
apply(YiH9 head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->Ypo head bs msg u).
{ intros((Out&Obs) &_).
refine(YiGi head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold YE in Ap,E;rewrite E in Ap;injection Ap as<-.
rewrite Cur in Cr;injection Cr as<-;pose proof(proj1 Out)as(Et&Rt&_).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy&I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(YiEm a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec Entry Buf Fr Gap). }
refine(YiGw head start a u bs tx msg fence first lower ev rec tail root stack(w2n b) (conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill)))Nest _ Ptr Msg _(Yi0M x a bs tx msg fence first eq_refl Keys)(YiH9 head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns(Ya3 x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yem(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YPz;do 7 right;left;exact(conj(eq_sym Q)C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg4D(w2n fp)(globals(Ybg(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybg(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start s p lower M(Yab _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4K _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End QqM.
Module Qq2.
Import QcKF QbFG Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhb Qb3 QcM Qvk QaF Qa5 QbR Qbr QaR QaI QJ Qab QeG QjP QhE Qqg QcKU QcL1 QqM QcPq Qj1 QcL0 QeK QY QaL QG Qcx.
Open Scope N_scope.
Import ListNotations.
Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N) (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).
  Definition YiHC(a:state 64 F)frames(byte:N) := (exists ws item,YbY a bs ws item/\sourceBase<=w2n ws/\Ych a ws bs/\ (byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner/\ YbK a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/ ((byte=84 ->Ykj a bs pl rows n bo arr tx log builder msg fence first/\Yi0t a frames) /\ (byte=85 ->Yi2P a bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first frames) /\ (Ycx a bs tx msg fence first frames ->Yhzu a msg frames))).
Definition YiHD:=forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->live_history Live head x ->You bs tx msg fence first x ->Ypo head bs msg x ->forall a u byte,Yl a=Yl x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w byte)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->forall ev rec tail,YaI x ev rec tail -> ((byte=84/\Ycx a bs tx msg fence first((ev,rec)::tail)) \/ (byte=85/\exists y j pc,YiGj x y u j pc/\YbX start x/\ live_history Live head x/\Yan Yaq y=true/\Live y)) ->YiHC a((ev,rec)::tail)byte.
Lemma YiHE:reached QG.entry_call start driver head ->w2n bs<=w2n log -> (forall x,Live x ->Yam x bs pl rows n bo arr tx log builder msg fence first) ->YiHD ->Yi0v start head lower bs pl rows n bo arr tx log builder msg fence first(fun x=>payment_history Live head x/\You bs tx msg fence first x/\Ypo head bs msg x) /\ YiHA start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time((L&H) &Keys&Targets)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain(or_introl(conj eq_refl R)))as[(ws&item&W&B&P&_)|(Read&_)].
+refine(Yi2W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(Ya3 x a bs tx msg fence first Eq _(Tables x L)).
+exact(Read eq_refl).
- intros x y j Past On Run Next(L&H) (Ly&_)Cut Work Bank Keys Targets pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a Yar=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_&_&End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia)L H Keys Targets a u 85 eq_refl(QY.reached_trans _ _ _ _ _ _ At Here)Fa Body Bound ev rec tail Chain(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws&item&W&B&P&Rows)|(_&Store)].
+destruct(Rows eq_refl)as(floor&kb&address&lo&inner&OK&Facts).
split;[exact(Yi2V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(write_guard a bs tx msg fence first((ev,rec)::tail))W B P Gap Facts OK)|].
intros ReservedAt w q(hp&_&_&_&_&Cache)p r I base len Rel d size Seg _.
pose proof(proj2(Yi2W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(Ya3 x a bs tx msg fence first eq_refl _(Tables x L))ReservedAt))as Apart.
exact(Apart hp w q(cache_transfer a(Yl a)hp w q eq_refl eq_refl eq_refl Cache)base len d size(ex_intro _ p(ex_intro _ r(conj I Rel)))Seg).
+exact(Store eq_refl).
Qed.
End Storage.
End Qq2.
Module QcQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlt QblJ Qb3 QZ Qd5 Qnn QbR QsP QbF Qh3 QCZ Qab Qaj QcKa Q6n Qov QlL QJx QaQ QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiHF(s t:S)ev rec tail l bs tx msg fence first hp more:YaI s ev rec tail ->YOs s more ->YZ t bs tx msg fence first more ->xinv ev rec tail l t ->Ygss s t bs tx msg fence first ev hp ->exists X,YZ t bs tx msg fence first X/\ (forall b len,more b len ->X b len) /\ forall h d c,Yj t ev 88=panSem.Word h ->Yj t h 0=panSem.Word d ->Yj t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d(8*c).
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
+exact(YiM t bs tx msg fence first more fresh Rt Post).
+split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.
Theorem YiHG(s t:S)ev rec tail l root stack bs tx msg fence first hp:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Ys2 s msg ->YsS s bs tx msg fence first ->YuH s ->Yfk s t bs tx msg fence first ->Ygss s t bs tx msg fence first ev hp ->rj_inv s ev rec tail l bs tx msg fence first t ->Ys2 t msg/\YsS t bs tx msg fence first/\YuH t.
Proof.
intros C N(_& (_&Tl&_) &_)Ptr Floor(owns&R&Old)Order Move Headers(Xt& (del&Dt&DC) &Obs).
pose proof Headers as(Del&Log).
pose proof R as(h&_&_&_&H&_&_&_&_&_&MF&FH&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Back:forall b len,YcK t ev b len ->YcK s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(Yi1K s t ev rec tail root stack(Yi1J msg)C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+exact(Floor ev rec tail C ev rec(or_introl eq_refl)b len A).
+unfold Yi1J;lia.
- split.
+destruct(Move owns R)as(more&Rt&Sub).
assert(P:YOs s more).
{ intros e c rest K p r I b len Item;exact(Sub b len(Old e c rest K p r I b len Item)). }
destruct(YiHF s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)as(X&RX&InX&Vec).
exists(fun b len=>X b len \/del b len);split.
*exact(YiM t bs tx msg fence first X del RX Dt).
*refine(Yi1K s t ev rec tail root stack(fun b len=>X b len \/del b len)C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len[D|(q&c&S0&Data&Cap&Small&Low& ->)].
++right;exact(proj1(DC ev rec(or_introl eq_refl)b len D)).
++left;exact(Vec q b c S0 Data Cap Small Low).
+refine(Yi1H s t ev rec tail root stack C N Tl Order St Obs _ _).
*intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0&D0&C0)|(_&Size&_)];[exact(Big q d A0 D0 C0)|lia].
*intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n(Old ev rec tail C p r(or_intror I)a n W));lia.
Qed.
Theorem YiHH(start x a u y:S)root stack ev rec tail l bs tx msg fence first hp:Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x ->xinv ev rec tail l a ->Yn a hp ->Yfk a u bs tx msg fence first ->Ygss a u bs tx msg fence first ev hp ->rj_inv a ev rec tail l bs tx msg fence first u ->Yvh start y/\Ys2 y msg/\YsS y bs tx msg fence first/\YuH y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:YaI a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(YhJ x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
destruct(YiHG a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr(Yzm x a msg Begin Floor)(YBY x a bs tx msg fence first Begin Own) (YEW x a Begin Order)Move Headers J)as(New&Owned&Ord).
destruct J as(Xu&_&Obs).
split.
- refine(Yi2n start x y ev rec tail l Full Chain Time _(Ygw u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(Yzm u y msg End New)(conj(YBY u y bs tx msg fence first End Owned) (YEW u y End Ord))).
Qed.
End QcQ1.
Module QcQ2.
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
Import Qjr QbYJ QbYM QbZ4 QblO QBG QbY8 QbY7 QbZ3 Qbl7 QblL QblN QbYL QbiB QbiD QdU Qb3 QJN QbiJ Qih QZ QT Qag Qcl Qan QaF Qaa QfI QaG Qah QcLA QaE QQ Qa9 QbF Qac Qai Qaq QJ QaW Qab Qov QY QnA QN Qdm SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiHI input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykp s bs tx msg fence first ev ->Yi1C s ev ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s hp ->Ygsv s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKY input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygsf input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Rel.
destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables&Cov&_).
destruct(Cov hp Hp)as(cursor&Ptr&Grow&_).
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab&keys&nodes&ord&oc&size&stride&_&_&_& (q&data&count&cap&S& (V0&V8&V16) &_) &_).
rewrite Slot in S;injection S as<-;exact(Ample l data Slot V0). }
destruct(Ygsx input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Log Big(fun owns Rt=>Ya3 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))) (proj1(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))Ptr Call)as(SlotT&Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above&Rest)];[now left|right;split;[lia|exact Rest]].
Qed.
Theorem YiHJ input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykp s bs tx msg fence first ev ->Yi1C s ev ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s hp ->Ygt0 s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YDK h x site args At Here)as Path.
pose proof(YKY input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(hp=top)by(unfold Yn in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YgOv s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YgPP s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgPY s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base&len&Seg&Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(Y12 input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YgPR input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor) (proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call Pre)as(_&_&Keep).
split;[|split].
- destruct Packet as(tab&keys&nodes&ord&max&size&stride&Pub&_).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))).
- intros base len(d&keys&nodes&ord&c&S0&K&N&O&C&Rest).
destruct Packet as(tab&ok&on&oo&oc&size&stride&Pub&_& (_&_&_&_&Roof) &_).
assert(Sz:Yj z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _(or_intror(or_introl eq_refl)))Pub).
rewrite Sz in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj z tab i=Yj s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(YiHI input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
Theorem YiHK input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykp s bs tx msg fence first ev ->Yi1C s ev ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s cursor ->Ygt0 s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycc s x bs tx msg fence first).
{ refine(YgRr h x site args(fun u=>Ycc s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yjg u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygsf input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKY input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygnm input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfa s u y _ _ _ _ _ Pre(Ya3 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi2s input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y12 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(cursor=hp)by(unfold Yn in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(Ygt4 s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YgRr h x site args(fun u=>Ygsv s u ev l hp bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(Ygsw s u w ev l hp bs tx msg fence first Pre _ _).
+unfold YgOx,Yj;rewrite(f_equal fst Data:memory w=memory u);auto.
+intros owns Rt;refine(Yjg u w bs tx msg fence first owns Rt Dm By _ _).
*intros name _;now rewrite(f_equal snd Data:globals w=globals u).
*intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YKY input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YGV s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub&Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(YiHI input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ A)C Ent)as Into.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End QcQ2.
Module QcQ3.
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
Import Qjr QblJ QblS QblV QblN QdU QJN Qb1 Qfb Qd5 QaF QbR QbI Qah QcLA QaE QsP Qhy Qqe QQ QbF Qac Qai QJ Qov QcQ2 QeK QN Qdm QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiHL input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->YuH s ->Ygss s t bs tx msg fence first ev hp/\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybw s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(Yi2v input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Log Buf(proj1(Yi1E s ev rec tail l O Chain X))t Run)). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof X as(Live& (Packet&_) &_&Slot).
refine(Ygt2 s ev l hp bs tx msg fence first t Slot _).
refine(YgtB s ev rec l hp bs tx msg fence first Yz s t lower Ms(proj1 Live) (reached_root _ _)Fetch Fr Gap(YcS s ev rec Live)Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++ [strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Ygt8 input ctxt s0 k Yz s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(YiHJ input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(YiHK input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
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
Import SourceSemantics Parameters.
Import HostMemory.
Import QnD Qve QbSn QbRv QlS QZ Qgi Qhv Qnn Qaa QfI QbR QaG QbF QAk Qcp QcKa Qov QlL QJx QaQ QN Qa3 QiA Qae Qru.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Definition pop_origin(u t:S)parent(hp:word 64):Prop:= (forall b len,YeP t parent b len ->YeP u parent b len \/w2n hp<=w2n b) /\ exists l,Yj u parent 88=panSem.Word l/\Yj t parent 88=panSem.Word l/\ forall top,Yn t top ->YgCD u t l(w2n hp)top.
  Definition YiHM(s t:S)ev bs tx msg fence first:=forall owns,YZ s bs tx msg fence first owns ->YOs s owns ->exists more,YZ t bs tx msg fence first more/\ (forall b len,owns b len ->more b len) /\ (forall b len,YcK t ev b len ->~YcK s ev b len ->more b len).
Lemma YiHN(s t:S)child top ev rec tail root stack bs tx msg fence first hp stop:YaI s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->YuS s child top((ev,rec)::tail) ->Ys2 s msg ->YsS s bs tx msg fence first ->YuH s ->Yn s hp ->Yn t stop ->Ya6 t ev rec ->Yd9 s t ev rec ->pop_origin s t ev hp ->YiHM s t ev bs tx msg fence first ->Ys2 t msg/\YsS t bs tx msg fence first/\YuH t.
Proof.
intros Current Nested(_&All&_)Floor(owns&Reg&Seg)Old Ptr Stop(Et&Ct&_)Obs Origin Move.
destruct(Move owns Reg Seg)as(more&New&Sub&Add).
destruct Reg as(h&_&_&_&H&_&_&_&_&_&Room&Limit&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Advance:forall b len,YcK t ev b len ->YcK s ev b len \/w2n hp<=w2n b).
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
assert(Full:Yzu s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _ C(proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Only:forall e q rest,YaI t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YE in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcK t p b len ->YcK s p b len).
{ intros p r I;destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y3U s t ev p r High Fr Above(Full p r I)). }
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
*injection Pair as<- <-;destruct(classic(YcK s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec(or_intror(or_introl eq_refl))b len A)).
-- exact(Add b len Item Fresh).
*exact(Sub b len(Seg child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item))).
+intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
*intros v d V D Cap;rewrite End in V;injection V as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d Slot D0 C0)|lia].
*split.
-- refine(Yi1F s t tail Prior _ Back).
intros p r I;destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi1G s t ev p r High Fr Above(Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r(or_intror(or_intror I))a n Back));lia.
Qed.
End Cleanup.
End QcQ4.
Module QcQ5.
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
Import Qbxb Qb3 Qbxa QbxR Q95 QZ QU Ql8 Qaa Qao QfI Qql QUA QQ QXV QcQ4 QeK QlS QN QbAE Qae Qwk Qnn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YiHO {F}(x y:state 64 F)ev:=Yj y ev 136=Yj x ev 136/\Yj y ev 88=Yj x ev 88/\ (forall tab,Yj y ev 136=panSem.Word tab ->forall i,i<=80 ->Yj y tab i=Yj x tab i) /\ (forall l,Yj y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yj y l i=Yj x l i).
Lemma YiHP {F}(x y:state 64 F)ev rec:YcC x ev rec -> (forall q,Yep x ev q ->memory y q=memory x q) ->YiHO x y ev.
Proof.
intros(tab&k&n&o&c&z&w&Pub&_& (_&_&_&_&Top) &_)Keep.
assert(D:Yj y ev 136=Yj x ev 136)by(apply Keep;left;exists tab;split;[exact Pub|right;now left]).
assert(L:Yj y ev 88=Yj x ev 88)by(apply Keep;left;exists tab;split;[exact Pub|now left]).
refine(conj D(conj L(conj _ _))).
- intros t Slot i Hi;rewrite D,Pub in Slot;injection Slot as<-.
apply Keep;left;exists tab;split;[exact Pub|right;right;left].
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- intros l Slot i I;rewrite L in Slot.
apply Keep;right;exists l;split;[exact Slot|exists i;split;[destruct I as[->| ->];cbn;auto|reflexivity]].
Qed.
Lemma YiHQ {F}(x y:state 64 F)ev:YiHO x y ev ->forall b len,YeP y ev b len ->YeP x ev b len.
Proof.
intros(Pub&_&Copy&_)b len(d&k&n&o&c&S0&K&N&O&C&Rest).
rewrite(Copy d S0)in K,N,O,C by lia.
exists d,k,n,o,c;rewrite<-Pub;auto 8.
Qed.
Lemma YiHR {F}(x y:state 64 F)ev:YiHO x y ev -> (forall b len,YcK y ev b len ->YcK x ev b len) /\ forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_&Slot&_&Copy).
assert(Log:forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite<-Slot,<-(Copy v S0 0),<-(Copy v S0 16)by auto;auto. }
split;[|exact Log].
intros b len[I|(v&c&S0&D&Size&More)].
- left;exact(YiHQ x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
Lemma YiHS(s u z t:T)ev rec(hp h endhp:word 64)bs tx msg fence first:YH ev ->YcC u ev rec ->YcC t ev rec ->YiHO s u ev ->YiHO z t ev ->Yn z endhp ->w2n hp<=w2n h -> (forall top,Yn t top ->w2n endhp<=w2n top) ->YhGV u z ev h ->YhGm u z bs tx msg fence first ev ->Ycc z t bs tx msg fence first ->pop_origin s t ev hp/\YhGm s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow(Del&v&Open&Close&Vec)Add Pass.
destruct(YiHR s u ev Prefix)as(Past&Pre).
destruct(YiHR z t ev Suffix)as(Back&Post).
split.
- split.
+intros b len D.
destruct(Del b len(YiHQ z t ev Suffix b len D))as[Old|New].
*left;exact(YiHQ s u ev Prefix b len Old).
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
destruct(YhGn u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+left;exact(Past b len Old).
+now right.
Qed.
Lemma YiHT(s t:T)ev rec hp bs tx msg fence first:YH ev ->YcC t ev rec ->YiHO s t ev ->pop_origin s t ev hp/\YhGm s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(YiHR s t ev Same)as(Back&Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(YiHQ s t ev Same b len A)|].
destruct Packet as(_&_&_&_&_&_&_&_&_&_& (q&d&n&c&P& (D&_&C) &_) &_).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.
Theorem YiHU(s u z t:T)child parent previous bs pl rows n bo arr tx log builder msg fence first frames(hp:word 64):Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcC u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(Ydl,u)=(None,z) ->YcC t parent previous ->YiHO s u parent ->YiHO z t parent -> (forall h,Yn u h ->w2n hp<=w2n h) -> (forall endhp top,Yn z endhp ->Yn t top ->w2n endhp<=w2n top) ->Ycc z t bs tx msg fence first ->pop_origin s t parent hp/\YhGm s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf66 u z h M Ptr Al Limit Run)as(top&P&A&Span).
exact(YiHS s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix P(Low h Ptr) (fun last=>Grow top last P) (YhGl u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run) (YhGo u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor Run)Pass).
Qed.
End QcQ5.
Module QcQ6.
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
Import Qlt Qbxb Qb3 QJN Qbiz QZ QU Ql8 Qnn Qao QfI QbR Qql QUA QQ QlL QcQ4 QcQ5 QJx QeK QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiHV(s u:T)child top parent prev rest bs tx msg fence first:YaI s child top((parent,prev)::rest) ->Ys2 s msg ->YsS s bs tx msg fence first ->YH parent ->YcC u parent prev ->YiHO s u parent ->Yfk s u bs tx msg fence first ->Ycx u bs tx msg fence first[(parent,prev)] /\ Ykp u bs tx msg fence first parent.
Proof.
intros C Floor(owns&R&Seg)Fr Full Same Pass.
destruct(Pass owns R)as(more&Ru&Sub).
destruct(YiHR s u parent Same)as(Back&_).
assert(Both:forall b len,YcK u parent b len ->more b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)|exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:YcK u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists more;auto].
Qed.
Theorem YiHW(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaI s child top((parent,prev)::rest) ->Ys2 s msg ->YsS s bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->YcC u parent prev ->YcC t parent prev ->mapped u ->Ya u(strlit "child")child ->Yer u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydl,u)=(None,z) ->YiHO s u parent ->YiHO z t parent -> (forall hp h,Yn s hp ->Yn u h ->w2n hp<=w2n h) -> (forall endhp stop,Yn z endhp ->Yn t stop ->w2n endhp<=w2n stop) ->Yfk s u bs tx msg fence first ->Ycc z t bs tx msg fence first ->Yfk s t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yj z msg i=Yj u msg i) /\ (forall hp,Yn s hp ->pop_origin s t parent hp) /\ YhGm s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(YiHV s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&LogSpace).
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(YfyX u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)as(Logs&Base).
destruct(Ygp6 u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Logs Base Run)as(Move&Words).
split.
- intros owns R;destruct(Pass owns R)as(more&U&Sub).
exists more;exact(conj(End more(Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,Yn s hp ->pop_origin s t parent hp/\YhGm s t bs tx msg fence first parent).
{ intros hp P;exact(YiHU s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]hp Chain(or_introl eq_refl)Full M Fr Gap Ch(proj1(proj1 I))I Logs Base Run Next Prefix Suffix(fun p=>Low hp p P)Grow End). }
destruct Own as(_& (hp&_&_&_&P&_) &_).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
Qed.
End QcQ6.
Module QcQ7.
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
Import Qlt QbkM QbwI Qnn QfI Qov QcQ4 QaQ QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma YiHX {F}(s t:state 64 F)ev rec bs tx msg fence first hp stop:YcC s ev rec ->YcC t ev rec ->Yn t stop ->Yi1C s ev ->pop_origin s t ev hp ->Yfk s t bs tx msg fence first -> (forall b len,YcK t ev b len ->24<=len ->YcK s ev b len \/ (w2n msg+176<=w2n b/\exists owns,YZ t bs tx msg fence first owns/\owns b len)) ->YiHM s t ev bs tx msg fence first.
Proof.
intros(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_) (tab&k&n&o&c&z&w&Pub&Ready&_)Ptr Big(_&l&Pre&Post&Vec)Pass Growth owns R Seg.
destruct(Pass owns R)as(more&T&Sub).
exists(fun b len=>more b len \/(YcK t ev b len/\~YcK s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(Ygr8 t bs tx msg fence first more _ T _).
intros b len[I|(A&New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v&cap&Slot&Data&Size&Small&Low& ->)].
- exact(proj1(YhEP t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D&C)|(_&_&_& [Min|One])].
+exfalso;apply New;right;exists l,cap;auto 8.
+lia.
+rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_&Back)];[contradiction|exact Back].
Qed.
End QcQ7.
Module QcQ8.
Import Qjx QcP9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QX2 Qve Qlt Qbxb Qbvr Qbzi QbwJ Qbzk QcM QZ Qaw Qgi Qhv Qaa Qcn FrameIterationWork Qa5 Qao QfI QbR Qah Qcs Qbr QaR QQ QaI QbF Qac QCZ Qai Qcp QJ Qov QlL QcQ7 QcQ4 QJx QlS Qm1 QY QN QG QiA Qae Qru.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiHY(y:T)frames:packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec]tail IH];[exact(fun h=>h)|].
intros(_&Old&High);exact(conj(IH Old)High).
Qed.
Definition YiHZ(x y:T)bs tx msg fence first parent prev(rest:list(word 64*word 64)):=YcC y parent prev/\ (forall p r,List.In(p,r)rest ->YhK8 x y p) /\ Yfk x y bs tx msg fence first/\ (forall hp,Yn x hp ->pop_origin x y parent hp) /\ YhGm x y bs tx msg fence first parent.
Lemma YiHa input ctxt s0 k cut head bs tx msg fence first(x y:T)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->YbX start x ->YbE(dec_clock x)y j ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x -> (forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya6 y parent prev ->Yd9 x y parent prev ->Yj y msg 32=Yj x msg 32/\YiHZ x y bs tx msg fence first parent prev rest) ->Yj y msg 32=Yj x msg 32/\Yvh start y/\Ys2 y msg/\YsS y bs tx msg fence first/\YuH y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEb input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd9 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaI x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaM _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya6 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(Target&Parent&Keep&Pass&Origin&New).
split;[exact Target|].
pose proof Own as(_& (hp&_&_&_&Hp&_) &_).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old&_&Packet&_) & (l&Place&Slot) &_).
assert(Placed:YDI y parent prev l/\Yj y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+rewrite<-B;unfold Yj;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+rewrite<-Size;unfold Yj;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_&v&Open&Close&_);rewrite Slot in Open;injection Open as<-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Ct:YaI y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T0);injection T0 as<- <- <-.
exact(Yqp x y parent prev _ _ More(proj1(YqF _ _ _ _ _ Sub))Obs). }
pose proof Own as(owns&R&_).
destruct(Pass owns R)as(_& (stop&_&_&_&Stop&_) &_).
destruct(Order child rec _ C)as(_& (Big&_) &_).
pose proof(YiHX x y parent prev bs tx msg fence first hp stop(proj1(proj2 Packet)parent prev(or_introl eq_refl))Parent Stop Big Origin Pass New)as Move.
pose proof(YiHN x y child rec parent prev rest root _ bs tx msg fence first hp stop C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Yck head x Pre))).
assert(Tail:Yzu y rest).
{ refine(Yf8A x y root stack0 parent prev rest hp Sub(fun p r I=>proj1(proj2 Packet)p r(or_intror I))Hp(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YNG YR(dec_clock x)y low _(proj1 Mx)_ _ _ A Run Logic.I);vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite Yo in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(YiHY y _(proj2(proj2 Post)parent prev rest Ct))as Ord.
pose proof(YhEQ y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(YhK6 start x y(cut+1)child rec parent prev rest M(Yab _ _ _ D)U P ltac:(lia)ltac:(lia)Full C Obs St R9(conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End QcQ8.
Module QcQ9.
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
Import Qlt QcQ5 QJN Qbzz QbbW QU Ql8 Qao QfI QbR Qql QUA QQ Qov QlL QcQ6 QJx QlS QN Qar Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiHb(s u z:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaI s child top((parent,prev)::rest) ->Ys2 s msg ->YsS s bs tx msg fence first ->YuH s ->YH parent ->w2n child+280<=w2n parent ->YcC u parent prev ->mapped u ->Ya u(strlit "child")child ->Yer u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydl,u)=(None,z) ->YiHO s u parent ->Yfk s u bs tx msg fence first ->YcC z parent prev/\ (forall p r,List.In(p,r)rest ->forall b len,YeP s p b len ->forall q,YA b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(YiHV s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&Logs).
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
split;[exact(YhKd u z parent prev h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(YfyX u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)Logs)as(Log&Base).
destruct(Order child top _ C)as(_& (_&_&Earlier) &_).
destruct(Own)as(owns&R&Seg).
destruct(Pass owns R)as(more&Ru&Sub).
destruct Ru as(h' &_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
intros p r Old b len Part q Cell.
refine(YgVe u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run q(or_intror _)).
pose proof(Seg child top _ C p r(or_intror(or_intror Old))b len(or_introl Part))as A.
destruct(Fit b len(Sub b len A))as(_&_&Roof).
unfold YA in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(YiHR s u parent Prefix)a size Item)as Back.
pose proof(Earlier a size Back p r Old b len(or_introl Part));lia.
Qed.
End QcQ9.
Module QcQA.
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
Import Qlt Qb3 QU Ql8 Qao QfI QbR Qql QUA QQ Qwk Qov QlL QcQ6 QcQ8 QcQ9 QcQ5 QJx QaS QlS QN Qar QbAE Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YUk {F}(s u z:state 64 F)parent(rest:list(word 64*word 64)):=memaddrs z=memaddrs u/\ (forall low,YaK low(globals u) ->YaK low(globals z)) /\ (forall p,Yep u parent p ->memory z p=memory u p) /\ (forall p r,List.In(p,r)rest ->forall b len,YeP s p b len ->forall q,YA b len q ->memory z q=memory u q).
Definition YiHc {F}(s t:state 64 F)child parent prev rest bs tx msg fence first:= (YUk s s t parent rest/\Yfk s t bs tx msg fence first) \/exists u z pl rows n bo arr log builder,mapped u/\Ya u(strlit "child")child/\ Yer u parent prev bs pl rows n bo arr tx log builder msg fence first/\ evaluate(Ydl,u)=(None,z) /\ YUk s s u parent rest/\YUk s z t parent rest/\ Yfk s u bs tx msg fence first/\Ycc z t bs tx msg fence first.
Lemma YiHd(s u z:T)parent rest:YUk s u z parent rest ->forall h k,Yn u h ->w2n h<=w2n Yy ->Yn z k ->w2n h<=w2n k.
Proof.
intros(_&Grow&_)h k H Lim K.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Lim))))as(t&P&L&_).
unfold Yn in K;rewrite K in P;injection P as<-;exact L.
Qed.
Lemma YiHe(s t:T)parent prev rest bs tx msg fence first:YH parent ->YcC s parent prev ->YUk s s t parent rest ->Yfk s t bs tx msg fence first ->YiHZ s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before(D&Grow&Words&Park)Pass.
pose proof(YiHP s t parent prev Before Words)as Band.
pose proof(Yoi s t parent prev Before D Grow Words)as After.
refine(conj After(conj(fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(YiHT s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(YiHT s t parent prev(n2w 0)bs tx msg fence first Fr After Band)).
Qed.
Lemma YiHf(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaI s child top((parent,prev)::rest) ->Ys2 s msg ->YsS s bs tx msg fence first ->YuH s ->YH parent ->w2n child+280<=w2n parent ->YcC s parent prev ->mapped u ->Ya u(strlit "child")child ->Yer u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydl,u)=(None,z) ->YUk s s u parent rest ->YUk s z t parent rest ->Yfk s u bs tx msg fence first ->Ycc z t bs tx msg fence first ->YiHZ s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D&G&Keep&Park).
pose proof Last as(D' &G' &Keep' &Park').
pose proof(YiHP s u parent prev Before Keep)as Prefix.
pose proof(Yoi s u parent prev Before D G Keep)as Full.
destruct(YiHb s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged&Protected).
pose proof(YiHP z t parent prev Merged Keep')as Suffix.
pose proof(Yoi z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,Yn s hp ->Yn u h ->w2n hp<=w2n h).
{ destruct Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
intros x h H K;unfold Yn in H;rewrite Ptr in H;injection H as<-.
exact(YiHd s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,Yn z h ->Yn t stop ->w2n h<=w2n stop).
{ destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf66 u z hp M Ptr Al Limit Run)as(h&P&_&_&Hi).
intros k stop H T0;unfold Yn in H;rewrite P in H;injection H as<-.
exact(YiHd s z t parent rest Last h stop P Hi T0). }
destruct(YiHW s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move&_&Origin&Add).
refine(conj After(conj _(conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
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
Import QOh Qlt Qb4m Qb3 Qt4 Qbzk QZ Qaa Qao QfI QbR QCZ QgR QbBw QlL QcQA QeK QlS QN Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiHg(s u z:T)parent prev rest:YcC s parent prev ->YUk s s u parent rest -> (forall p r,List.In(p,r)rest ->forall b len,YeP s p b len ->YeP u p b len) ->YUk u u z parent rest ->YUk s s z parent rest.
Proof.
intros P(D&Grow&Keep&Park)Lift(Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y8c u s parent prev q(Yoi s u parent prev P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y8c s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len(Lift p r Old b len Part)q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition pop_transfer {F}(en mid:state 64 F)parent prev rest bs tx msg fence first:=YcC en parent prev/\YUk en en mid parent rest/\ Yfk en mid bs tx msg fence first/\ forall p q,List.In(p,q)rest ->forall b len,YeP en p b len ->YeP mid p b len.
Lemma YiHh(en mid t:T)child parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first ->YiHc mid t child parent prev rest bs tx msg fence first ->YiHc en t child parent prev rest bs tx msg fence first.
Proof.
intros(F&First&Pass&Lift)[(Span&Rest)|(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Span& (D&G&W&Park) &R&End)].
- left;exact(conj(YiHg en mid t parent prev rest F First Lift Span) (YqH en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(YiHg en mid u parent prev rest F First Lift Span) (conj _(conj(YqH en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.
Lemma YiHi(s u:T)parent prev rest bs tx msg fence first:YH parent ->scratchStart<=w2n prev ->YcC s parent prev ->Yzu s rest -> (forall p r,List.In(p,r)rest ->YH p) ->YkO s u ->Ycc s u bs tx msg fence first -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YhK8 s u p) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames(High&_&D&Grow)Pass Park.
change(w2n Yy)with scratchStart in High.
assert(Span:YUk s s u parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(Yfg s parent prev Full)as Pair.
destruct(Yf7s s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YKS s parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,YeP s p b len ->YeP u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P&Roof&_).
destruct(Older p r I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yj u p 136=Yj s p 136).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YC2 u s p tab b len(eq_trans Slot Pub) (eq_sym Slot)_ A).
intros i[<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;rewrite Yo by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:Yfk s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.
Lemma YiHj(start s u:T)child rec parent prev rest bs tx msg fence first log:YaI s child rec((parent,prev)::rest) ->Yvh start s ->YsS s bs tx msg fence first ->YH parent ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)rest ->YH p) ->YkO s u ->Ycc s u bs tx msg fence first ->YJK s u log -> (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP s p b len ->YerC s log b len) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head(owns&R&Seg)Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiHi s u parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)))as(Base&Size&Roof).
assert(Bound:forall hp,Yn s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yn in H;rewrite Ptr in H;injection H as<-;exact Roof. }
exact(proj2(Journal b len(fun _=>False)Base Size Bound(Clear p r Old b len Part))).
Qed.
End QcQB.
Module QcQC.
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
Import Qb3 QbW QgB Qag QfX Qd3 Qhj QbL Qao QaG QQ Qcp Qab QaS QrL QnA QN Qf0 Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiHk {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaK low(globals s) ->YaK low(globals t)) /\ (forall a,w2n a<scratchStart ->memory t a=memory s a) /\ (forall a,Ye3 ev rec a ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycc s t bs tx msg fence first.
Lemma YiHl {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 t ev rec ->evaluate(YxA,s)=(None,t) ->YiHk s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YoS en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
destruct(Yup en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low(hp&Ptr&Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(Yjg s(set_locals(locals s)u)_ _ _ _ _ _ Rt D Byte Keys(fun a B=>Words a ltac:(lia))).
Qed.
Lemma YiHm {F}(x y:state 64 F)ev rec:Yl y=Yl x ->YiHk x y ev rec.
Proof.
intros Eq;refine(conj(f_equal(@memaddrs 64 F)Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal(@globals 64 F)Eq:globals y=globals x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- intros;apply Ya3;exact Eq.
Qed.
Lemma YiHn {F}(x y z:state 64 F)ev rec:YiHk x y ev rec ->YiHk y z ev rec ->YiHk x z ev rec.
Proof.
intros(D&G&W&H&R)(D' &G' &W' &H' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))(conj(fun a B=>eq_trans(H' a B)(H a B))_)))).
intros bs tx msg fence first;apply(Yfa x y z);auto.
Qed.
Lemma YiHo {F}(z y:state 64 F)ev rec:mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 y ev rec -> (Yl y=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->YiHk z y ev rec.
Proof.
intros M Fr Low Gap St[Eq|(h&u&H&Run&Y)].
- exact(YiHm z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya6 u ev rec)by(change(Ya6(Yl u)ev rec);now rewrite<-Y).
exact(YiHn z h y ev rec(YiHm z h ev rec H) (YiHn h u y ev rec(YiHl h u ev rec Mh Fr Low Gap Su Run) (YiHm u y ev rec Y))).
Qed.
End QcQC.
Module QcQD.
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
Import Qb3 Q9v Qao QcQC QaS Qps QnA QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition pop_word(ev rec a:word 64):=w2n a+8<=scratchStart \/ (w2n rec+104<=w2n a/\w2n a<w2n ev/\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Definition pop_tail {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaK low(globals s) ->YaK low(globals t)) /\ (forall a,pop_word ev rec a ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycc s t bs tx msg fence first.
Lemma YiHp {F}(s t:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YiHk s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap(D&G&Heap&Keep&R).
refine(conj D(conj G(conj _ R))).
intros a[B|H];[apply Heap;lia|exact(Keep a(proj1(proj2(YfLJ ev rec a Fr Low Gap H))))].
Qed.
Lemma YiHq {F}(x y z:state 64 F)ev rec:pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D&G&W&R)(D' &G' &W' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))_))).
intros bs tx msg fence first;apply(Yfa x y z);auto.
Qed.
Lemma YiHr {F}(s t:state 64 F)ev rec:memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yy1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low(hp&Ptr&Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(Yjg s t _ _ _ _ _ _ Rt D B K(fun a A=>W a(or_introl A))).
Qed.
End QcQD.
Module QcQE.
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
Import Qb3 QUt QZ QA9 QT8 QC0 Qaa Qao Qakh Qaki QfI QaG QQ QUk Qxw QSB QcQA QcQD QaS QlS QN Qar Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition YiHs {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaK low(globals s) ->YaK low(globals t)) /\ (forall a,pop_word ev rec a -> (YaK(w2n a+8)(globals s) \/scratchStart<=w2n a) ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycc s t bs tx msg fence first.
Lemma YiHt {F}(s t:state 64 F)ev rec:pop_tail s t ev rec ->YiHs s t ev rec.
Proof. intros(D&G&W&P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.
Lemma YiHu ev rec a i:YH ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros(Lo&Hi&_)Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_&Small&_)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.
Lemma YiHv {F}(s t:state 64 F)ev rec r:code s=Yi ->YE s ev ->YH ev ->evaluate(YoL,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiHr s t ev rec D B(fun k _=>Y9I s t r k C Run)_).
intros a A;apply(YNn s t ev r C Ev Run).
intros i I;apply(YiHu ev rec a i Fr A);cbn in I;lia.
Qed.
Lemma YiHw {F}(s t:state 64 F)ev rec hp empty:mapped s ->YH ev ->YE s ev ->Yn s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s ev 216=panSem.Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->YiHs s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(YiHu ev rec a j Fr A);cbn in J;lia. }
destruct(Ydeg s t M Run)as(len&N&Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)N Ev Emp Run)as(Gl&Keep).
apply YiHt;apply(YiHr s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Yddx s t ev hp len(n2w 0)(proj1 M)Ev Ptr Hi Lo ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit Run)as(Keys&Span&_&_&_&Keep).
change(w2n Yy)with scratchStart in Span.
assert(Stop:Yn t(Ydds hp len))by(unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+intros l(h&Ph&Lim);unfold Yn in Ptr;rewrite Ptr in Ph;injection Ph as<-.
exists(Ydds hp len);split;[exact Stop|change(w2n Yy)with scratchStart;lia].
+intros a A H;refine(Keep a _(Away a A)).
destruct H as[(h&Ph&Lim)|High];[left|right;lia].
unfold Yn in Ptr;rewrite Ptr in Ph;injection Ph as<-;lia.
+intros bs tx msg fence first owns Rt.
refine(YF7 s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
*unfold Ydds,Yac;apply aligned_align.
*change(w2n Yy)with scratchStart;lia.
*now rewrite Keys,FLOOKUP_UPDATE.
*now rewrite Keys,FLOOKUP_UPDATE.
*intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.
Lemma YiHx {F}(x s t:state 64 F)parent prev rest hp:YH parent ->YcC s parent prev ->Yn s hp ->w2n hp<=scratchStart -> (forall p r,List.In(p,r)rest ->forall b len,YeP x p b len ->forall a,YA b len a ->YaK(w2n a+8)(globals s)) ->YiHs s t parent prev ->YUk x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older(D&Grow&Keep&_).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(Yzx s parent prev hp a(Yfg s parent prev Full)Fr Ptr A)as[H|H].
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
Import Parameters.
Import SourceSemantics.
Import Qlg QOh QeR Qb3 Qbzh Qbzu QZ Qao QfI QaY QQ QdO Qwk QAk QaA QbBw QbAh Qcp QJ QcQE QcQA QB8 QlS QgM Qmn QnA QN Qar Qap Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Lemma YiHy(s t:S)args ev rec r:mapped s ->YH ev ->Ya6 s ev rec ->YiV s ev ->YGM s ev rec ->YcC s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->globals t=globals s/\ (forall a,Yep s ev a ->memory t a=memory s a) /\ (forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit(l&Slot&Place)Full Run Flow.
destruct(YhK5 s t args ev rec r M Fr St Fit Run Flow)as(-> &G&_).
split;[exact G|].
destruct St as(Ev&Cur&Empty&base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest).
unfold YiV,Ybk in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YaD YF(discard "stack_push" args)s)as(k&W).
destruct(YCQ _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&j&A&L&Body&_& -> &_).
assert(Enter:QJ.entry_call s(strlit "stack_push")args body ls sh)by(exists vs;exact(conj A(conj L(Yeqq _ _ _ _ _ Run)))).
destruct(YEa s args body ls sh(proj1 M)Enter)as(-> &Width).
pose proof(Y0f(set_locals ls(dec_clock s))z ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit)(proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Body)as Keep.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(Yfg s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+assert(Apart:(forall q,Yj s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YTt s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold Ymu;lia.
+destruct(Yf8U s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
apply(YiHu ev rec a 16 Fr(or_introl Below));lia.
- intros a A0;apply Keep;[unfold Ymu;lia|apply(YiHu ev rec a 16 Fr(or_introl A0));lia].
Qed.
Lemma YiHz(x s u t:S)args ev rec rest r:mapped u ->YH ev ->Ya6 u ev rec ->YiV u ev ->YGM u ev rec ->YcC s ev rec -> (forall p q,List.In(p,q)rest ->forall b len,YeP x p b len ->w2n b+len<=scratchStart) ->YUk x s u ev rest ->evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\ YUk x s t ev rest/\forall bs tx msg fence first,Ycc u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old(D&Grow&W&Park)Run Flow.
pose proof(Yoi s u ev rec P D Grow W)as Pu.
destruct(YiHy u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G&Words&Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+now rewrite G.
+intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(Y8c u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b(Y8c s u ev rec b P W B)).
+intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold YA in A;lia.
- intros bs tx msg fence first owns Rt.
refine(Yjg u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End QcQF.
Module QcQG.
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
Import Qb3 Qbzu Qbzv QZ QA9 QC0 Qye Qao QfI Qu8 QaY QuU QQ QWP Qzs Quz Qto Qcp QcQE QcQF QcQA QaS QB8 QlS QN Qar Qa3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Definition YiI0(x s:S) (rest:list(word 64*word 64)):=forall p r,List.In(p,r)rest ->forall b len,YeP x p b len ->forall a,YA b len a ->YaK(w2n a+8)(globals s).
Theorem YiI1(x s t:S)p ev rec rest r hp: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->Yn s hp ->w2n hp<=scratchStart ->Yj s ev 216=panSem.Word(n2w 0) ->YiV s ev ->YGM s ev rec ->YcC s ev rec ->YiI0 x s rest -> (forall p0 q,List.In(p0,q)rest ->forall b len,YeP x p0 b len ->w2n b+len<=scratchStart) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUk x s t ev rest/\forall bs tx msg fence first,Ycc s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&Data&Push).
pose proof St as(Ev&Cur& (empty&Emp) &Pl).
pose proof(YiHw s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(YiHx x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(YfRQ s u ev rec hp empty M Ev Fr(or_introl Zero)Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys Ypv s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
pose proof(YfRe s u ev rec St W K)as Su.
assert(Fu:YiV u ev).
{ unfold YiV,Ybk,Yj in*;rewrite !W by(unfold hcell,YdHn;tauto);exact Fit. }
assert(Lu:YGM u ev rec).
{ refine(YhKU s u ev rec _ Log);intros i[->|[->| ->]];unfold Yj.
- apply W;unfold hcell,YdHn;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,YdHn;tauto. }
assert(Args:exists args,Yz6 p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists[YZL 0]|exists[YZL 1]];reflexivity. }
destruct Args as(args&Eq);rewrite Eq in Push.
destruct(YiHz x s u t args ev rec rest r(YI _ _ _ _ Data M)Fr Su Fu Lu Full Bound Span Push Flow)as(Heap&End&Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yy)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(Yfa s u t);[exact(proj2(proj2(proj2 Alloc))_ _ _ _ _)|apply Pass]].
Qed.
End QcQG.
Module QcQH.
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
Import Qlt Qbzu Qbzv QZ QA9 QC0 Qao QfI QQ Quz Qto QbBw Qcp QcQE QcQG QcQA QB8 QlS QN Qar Qa3 Q84 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
  Lemma YiI2(x s u v:S)ev rec rest:YcC s ev rec ->YUk x s u ev rest ->YUk x u v ev rest ->YUk x s v ev rest.
Proof.
intros P(D&Grow&Keep&Park) (Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y8c u s ev rec q(Yoi s u ev rec P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y8c s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition Y1V(s:S)ev rec:=Ya6 s ev rec/\YiV s ev/\YGM s ev rec/\ Yj s ev 216=panSem.Word(n2w 0).
Lemma YiI3(s t:S)ev rec:Y1V s ev rec ->YRA s t ->parent_fields s t ev ->Yj t ev 88=Yj s ev 88 ->Y1V t ev rec.
Proof.
intros(St&Fit&Log&Zero)Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold YBe;cbn;lia]. }
refine(conj(YfRe s t ev rec St(YfRH _ _ _ F)Keys)(conj _(conj _ _))).
- unfold YiV,Ybk in*;rewrite !K by tauto;exact Fit.
- refine(YhKU s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.
Theorem YiI4(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->Y1V s ev rec ->YcC s ev rec -> (forall p q,List.In(p,q)rest ->forall b len,YeP s p b len ->w2n b+len<=w2n hp) ->w2n msg+176<=w2n hp -> (forall a,evaluate(Yir,s)=(None,a) ->Yj a msg 32=Yj s msg 32/\ (forall p,scratchStart<=w2n p ->memory a p=memory s p) /\ YUk s s a ev rest/\Yfk s a bs tx msg fence first) ->evaluate(Yke,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yj t msg 32=Yj s msg 32/\YiHc s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target&High&Span&Pass).
assert(H:forall i,i<=232 ->Yj a ev i=Yj s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:Y1V a ev rec).
{ refine(YiI3 s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold YBe in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:Y1V c ev rec).
{ refine(YiI3 a c ev rec Ra(fun k _=>Y9I a c None k(proj1 Ma)Account) (YfRL a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YNn a c ev None(proj1 Ma)Ev Account).
intros j J;apply YfRE;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yn a hp)by(unfold Yn;rewrite(YfRX Yir s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yn c hp)by(unfold Yn;rewrite(Y9I a c None _(proj1 Ma)Account);exact Pa).
assert(Old:forall u:S,Yn u hp ->YiI0 s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold YA in Cell;change(w2n Yy)with scratchStart;lia. }
pose proof Span as(D&G&W&_).
pose proof(Yoi s a ev rec Full D G W)as Fa.
pose proof(YiHv a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YiHx s a c ev rec rest hp Fr Fa Pa Hi(Old a Pa)(YiHt a c ev rec Tail))as Ac.
pose proof(YiI2 s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc&Gc&Wc&_).
pose proof(Yoi s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St&Fit&Log&Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,YeP s p d len ->w2n d+len<=scratchStart)by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(YiI1 s c t YA1 ev rec rest r hp(or_introl eq_refl) (YI _ _ _ _ Account Ma)Fr Low Gap St Pc Hi Zero Fit Log Fc(Old c Pc)Bound End Flow)as(Heap&Ct&Last).
split.
{ rewrite<-Target;unfold Yj.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(YiI2 s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more&Ra0&Sub).
exists more;exact(conj(Last bs tx msg fence first more(proj2(proj2(proj2 Tail))bs tx msg fence first more Ra0))Sub).
Qed.
End QcQH.
Module QcQI.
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
Import Qb3 QUt QDO Qaz3 QiV Qb1 QHU QT QU Qxm Qao QfI QQ Quz QbDq QaA Qto QcQH QcQA QlS QnA QaQ QN Qar Qap Qae QCh.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import ListNotations.
  Lemma YiI5 {F}(s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop):mapped s ->Ya s(strlit "child")child ->YH child ->YqJ s child ->Ybi s child msg ->YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->evaluate(Yir,s)=(None,t) ->YZ t bs tx msg fence first owns/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\ (forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A&B)|(bound&account&storage&Access&_)].
- destruct(YaD YF Yir s)as(k&Debit).
destruct(YeWH s t child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
exact(conj(Yjg s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a)) (conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp&old&fresh&warm&_&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_).
destruct(YVR s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_&AR&SR).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfQJ en last bs tx msg fence first owns child bound account storage ret k M Name Fr(YiU s en bound child account storage eq_refl Access)Links(Yjg s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))Bs Tx Msg Body Debit)as(_&Post&Keep&Write&_).
split.
+refine(Yjg last(set_locals(locals s)last)_ _ _ _ _ _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+split;[exact Keep|].
intros a High;apply Write;intros[A|A];change(w2n hp<=scratchStart)in Hi.
*pose proof(YeWK _ _ _ AR a A);lia.
*pose proof(YeWK _ _ _ SR a A);lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiI6(s:S)ev rec(rest:list(word 64*word 64))bs tx msg fence first:=exists owns,YZ s bs tx msg fence first owns/\ owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,YeP s p b len ->owns b len.
Theorem YiI7(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->Y1V s ev rec ->YcC s ev rec ->Ya s(strlit "child")child ->YH child ->YqJ s child ->Ybi s child msg ->YiI6 s ev rec rest bs tx msg fence first ->evaluate(Yke,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yj t msg 32=Yj s msg 32/\YiHc s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links(owns&Rt&Bs&Tx&Msg&Older)Run Flow.
pose proof Rt as(h0&_&_&_&H0&_&_&_&_&FM&MF&FH&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
refine(YiI4 s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia)_ Run Flow).
- intros p q I b len L.
pose proof Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(proj2(proj2(Bounds b len(Older p q(or_intror I)b len L)))).
- intros a Call.
destruct(YiI5 s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)as(_&Keep&High).
split.
{ unfold Yj;apply(Keep fence(w2n first-w2n fence)_ Msg).
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
*intros l(h&H&B);exists h;rewrite(YfRX Yir s a None(proj1 M)(or_introl eq_refl)Call);auto.
*intros w W;pose proof(Yfg s ev rec Full)as Pair.
destruct(Yzx s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(YKS s ev rec hp w Pair Fr Ptr W Old)as(b&len&Seg&Cell).
exact(Keep b len w(Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
*intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+intros X RX;pose proof(YiM s bs tx msg fence first owns X Rt RX)as Both.
destruct(YiI5 s a child bs tx msg fence first _ M Ch Fc Rdy Links Both(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post&_).
exact(ex_intro _ _(conj Post(fun b len(I:X b len)=>or_intror I))).
Qed.
End QcQI.
Module QcQJ.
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
Import Qb3 QJN Qt4 Qbgb QZ Qaa Qao QfI QbR QP5 Qab QlL QcQ6 QcQB QcQI QcQ5 QJx QeK QlS QaQ QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition Y8h {F}(s:state 64 F)parent prev rest bs tx msg fence first:=Ycx s bs tx msg fence first((parent,prev)::rest) /\ Ykp s bs tx msg fence first parent.
Definition YiI8 {F}(s:state 64 F)bs tx msg fence first:=exists owns,YZ s bs tx msg fence first owns/\ owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence).
Lemma YiI9(s u:T)child rec parent prev rest bs tx msg fence first:YaI s child rec((parent,prev)::rest) ->Ys2 s msg ->YsS s bs tx msg fence first -> (forall p q,List.In(p,q)((parent,prev)::rest) ->YH p) ->Yzu s((parent,prev)::rest) ->YkO s u ->pop_transfer s u parent prev rest bs tx msg fence first ->Y8h u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack(High&_) (Full& (D&Grow&W&_) &Pass&_).
pose proof(Yoi s u parent prev Full D Grow W)as Next.
destruct(YiHV s u child rec parent prev rest bs tx msg fence first C Floor Own(Frames parent prev(or_introl eq_refl))Next(YiHP s u parent prev Full W)Pass)as(_&Logs).
split;[|exact Logs].
destruct Own as(owns&Rt&Seg);destruct(Pass owns Rt)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yy)with scratchStart in High.
assert(Back:YeP s p b len).
{ refine(YC2 s u p tab b len Pub _ _ L).
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yo by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q(or_intror I)b len(or_introl Back))) (Floor child rec _ C p q(or_intror I)b len(or_introl Back))).
Qed.
Lemma YiIA(en x:T)parent prev rest bs tx msg fence first:Yl x=Yl(YfL en parent prev) ->Y8h en parent prev rest bs tx msg fence first ->Y8h x parent prev rest bs tx msg fence first/\ (YiI8 en bs tx msg fence first ->YiI6 x parent prev rest bs tx msg fence first).
Proof.
intros Eq((owns&R&Seg) &Log).
assert(Pass:Ycc en x bs tx msg fence first).
{ apply(Yfa en(YfL en parent prev)x).
- exact(proj1(YgjM en parent prev bs tx msg fence first)).
- exact(Ya3 _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:Ycx x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold YeP,Yj;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold Ykp,Yj;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above&Q&Rq&A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X&Rx&Bs&Tx&Msg).
destruct Chain as(Q&Rq&A).
exists(fun b n=>X b n \/Q b n).
refine(conj(YiM x bs tx msg fence first X Q(Pass X Rx)Rq) (conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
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
Import QN QT QJ QG QQ QaT Qae Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters SourceSemantics.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP Qaf Qac QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qa7 Q8w QtX.
Import QTf Q7n.
Import QdS QgN QH9 QI9 QvU QvZ Qeo Qdr QeW QpQ Qhu Qg5 QcR Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbM Qbh QbA Qa0 QaT Qbk QdC Qau Qay Qat Qck Qaa QZ Qab QU Qac QcQ QaP.
Import QJh QfR Qcu.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Y78 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya2 s bs pl rows n bo arr tx log builder ->Ya2 t bs pl rows n bo arr tx log builder ->forall hp stop,Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall h a,Yn s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group(_&_&_&_&_&_&_&_&G1&G2&_)hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite G1 in B;injection B as<-;rewrite G2 in U;injection U as<-.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(Yh7 s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybo s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(Yelx s t bs pl rows n bo arr tx log builder hp stop false spec r Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yelx s t bs pl rows n bo arr tx log builder hp stop true _ q Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem YiIB input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcH bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ (Yaw en ->Yaw last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart) (hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkD en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeCa input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Dir Snap ltac:(intros b len R;pose proof(Yvq en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeCd input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd5n input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Y1N en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
apply(Y78 en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte).
intros h0 x Ph;unfold Yn in Ph;rewrite(proj1 Dir)in Ph;injection Ph as<-;exact(Old x).
Qed.
Import Qag QT QiT.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YiIC input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcH bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yaw t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(Yem4 bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yeen Here));exact Nib. }
destruct(YiIB input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QcQK.
Module QcQL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW QcR Qan Qah Qai QQ QG QN QJ Qae QaT Qau Qay Qat Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QJh Qwl Qte Qfn Qbs Qaw QT QhD QaD QbB.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcQK QfR Qcu.
Theorem YiID input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcH bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yaw t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcH bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YwG in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiIC input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Ycb s en eq_refl Links)Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
pose proof(Ycb z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaE(If Yri YgK Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yj6 _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\ Yaw mid).
{ destruct(Yq3 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached QG.entry_call start YgK b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgK Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yab _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(Y1N b mid bs pl rows n bo arr tx log buf extra hp top Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
refine(Y78 b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yn in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
exact(conj Lt(conj Ct(Ycb mid t Result W))).
Qed.
End QcQL.
Module QcQM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qat QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT Qbj QT QTL Qaj.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q8a Q5N Q69 Q0c Qfn QSt Qbw QjN QaW.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Definition checked_account_tail:=match YekL with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example Ye7y:YekL=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example Yeko:prefix_target(Yfu "acct")[strlit "sender"]check=Some YekL/\ arithmetic_prefix(Yfu "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb2p Qb2s QcFJ.
Import Qba QcQL QfR Qcu Qaj QkR QdS QcI.
Lemma YIh {F}(s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yaw s ->Yaw t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(Yh7 s t tx Fl);intros;unfold Yj;now rewrite Mem|split].
- intros spec I;exact(YCm s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(Yid s t hp r Mem Dom Byte R)W)].
Qed.
Theorem YiIE input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yekj s tx h ->query_owned regions key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Yaw s ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\ Ya next(strlit "sender")key/\YD7 next tx key/\ YcH bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yaw next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Yeko as(Prefix&Pure).
destruct(Yg9 _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykm _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9a _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YekM input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite Ye7y in Sub,Seen.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yekj en tx h).
{ apply(Yekk s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhk4 input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yaw en).
{ apply(Ycb seen en eq_refl).
exact(YIh s seen Data(YbJ _ _ _ _ Seen) (Qbj.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YiID input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|exact(Ycb mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcQM.
Module QcQN.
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
Import QaC Qct QLn QbjR QbjA Qt4 QbgL QT QU Qlf QvH Qcm QQ Qac QJ Qab Qyr QbN4 Qvm QaL QN Qar QJj Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiIF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:let Tables:=fun u:state 64 F=>Yam u bs pl rows n bo arr tx log builder msg fence first in mapped s ->Tables s ->Yaw s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s Yjc en/\ mapped en/\Tables en/\Yaw en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcJ hp 32 a ->YA hp 32 a) /\ YgpI s en bs tx msg fence first hp/\YfV s en tx msg/\YrN s en bs tx msg/\ YkO s en/\YFz s en bs tx msg fence first/\ evaluate(Yjc,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygpk s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yac hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Yl7 _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(YfuB s en bs pl rows n bo arr tx log builder msg fence first hp next R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YOt s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _) (or_intror(YkT bs pl rows n bo arr tx log builder fence first)) (fun a L U _=>Above a L U)Links)as Le.
destruct(YgpJ s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(YgiU s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YA.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(Yov hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yde s hp p H Ptr)in Bound;lia].
Qed.
End QcQN.
Module QcQO.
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
Import QaC QfR Qct QLn QbjA QbjB Qb3 Qt4 QbgK QbjT QbgL QZ QT QU QvH Qcm QQ Qac QJ QaW Qab QEP QcQN QjQ QY QaL QN Qar QJj Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition Y34(s t:state 64 F):Prop:=Yaw t/\YgiQ s t/\Ycc s t bs tx msg fence first/\ YFz s t bs tx msg fence first/\YfV s t tx msg.
Definition YiIG(s t:state 64 F)hash:Prop:=Y34 s t/\YgpI s t bs tx msg fence first hash.
Lemma YiIH(s x y:state 64 F)hash:YiIG s x hash ->Y34 x y ->YiIG s y hash.
Proof.
intros((_&H&P&W&C) &Hash)(L&H' &P' &W' &C').
split;[|intros owns T;exact(P' _(Hash owns T))].
exact(conj L(conj(YgiR s x y H H') (conj(Yfa s x y _ _ _ _ _ P P') (conj(YgiT s x y bs tx msg fence first P W W') (Yhg s x y _ _ C C'))))).
Qed.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YiII pl rows n bo arr log builder(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->YiIG s x hash ->(forall a,YcJ hash 32 a ->YA hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y34 x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->YiIG s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y34 x y) ->Y34 s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YiIF s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret M R Links Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved&Updates&Back).
assert(Initial:YiIG s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YMS s en High)(conj _(conj Preserved C)))).
intros owns T;exact(YdZ en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached Yjc en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>YiIG s x hp).
assert(Current:forall x,I x ->Yam x bs pl rows n bo arr tx log builder msg fence first).
{ intros x((_&_&P&_) &_);exact(P(YS bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L&_) &_).
apply(YiIH s x y hp Px).
refine(conj(Ycb x y E L)(conj(YMS x y(Ynk x y E)) (conj(Ya3 x y _ _ _ _ _ E)(conj _(YgP x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(Ygpm en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(YiIH s x y hp Px).
destruct(YgpK x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P&Rec&Rep).
refine(conj(Yut x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+apply YMS.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
*intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D|intros low(q&Q&Bound)].
exists top;split;[exact T|rewrite(Yde x p q H Q)in Bound;lia].
+apply(YgiU x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIH s x y hp Px(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIH s x y hp Px(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty)). }
exact(proj1(Move fin t(YI _ _ _ _ Run M)Back Pfin)).
Qed.
End Publish.
End QcQO.
Module QcQP.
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
Import QaC QcQM QLn QbXD Qb3 QbgK QbgL QZ QT QHZ QHn QU QQ Qac QJ Qab Qaj QcQO QbMW QaL QnA QN Qcu.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y34 F bs tx msg fence first.
Lemma YiIJ(x y:state 64 F):Yaw x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(YIh x y E D B L)(conj _(conj _(conj _(conj _(Y7T x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(Yjg x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl)ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold Yj;now rewrite Mem.
Qed.
Lemma YiIK(s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_&H&P&W&C)(L&Hy&Py&Wy&Cy).
exact(conj L(conj(YgiR s x y H Hy) (conj(Yfa s x y bs tx msg fence first P Py) (conj(YgiT s x y bs tx msg fence first P W Wy)(Yhg s x y tx msg C Cy))))).
Qed.
Theorem YiIL(s t:state 64 F)key ret pl rows n bo arr log builder:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(YiIK s x y Sx(YiIJ x y(proj1 Sx)E D B)). }
assert(Pt:P t).
{ refine(Y18 s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(Yl y)).
{ intros Sy;exact(Lift y(YiIK s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(_&_&Pass&_);destruct(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzb s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(Yyw s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(YiIJ s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End QcQP.
Module QcQQ.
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
Import QZ QT QQ QYW Qac QJ QaW Qaj QcQP QcQO QN Qcu.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y34 F bs tx msg fence first.
Definition clear_effect(s t:state 64 F):Prop:=Step s t/\Yj t tx 32=Yj s tx 32.
Lemma YiIM(s x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->clear_effect s x ->clear_effect s y.
Proof.
intros D M B(X&Cell).
split;[exact(YiIK bs tx msg fence first s x y X(YiIJ bs tx msg fence first x y(proj1 X)D M B))|].
rewrite<-Cell;unfold Yj;now rewrite(f_equal fst D:memory y=memory x).
Qed.
Theorem YiIN(s t:state 64 F)ret:mapped s ->Yaw s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) -> (forall b u v value, (b=Yh guestFn_htab_set \/b=Yh guestFn_sk_make \/b=Yh guestFn_jdel) ->reached clear_storage s b u ->mapped u ->clear_effect s u ->evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->clear_effect s t.
Proof.
intros M L Run Writer.
refine(Yhnt s t(clear_effect s)ret M Run _ _ _ _).
- intros x y E;exact(YiIM s x y(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros x y _;exact(YiIM s x y).
- intros b u v value Kind At Eval Prev.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At(path_mapped _ _ _ _ M At)Prev Eval Time)as(Post&Cell).
exact(conj(YiIK bs tx msg fence first s u v(proj1 Prev)Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(YiIJ bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End QcQQ.
Module QcQR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QfR QLn QbbG Qb3 QbgK Qb8j QZ QT Q70 Qa2 QU Qdw Qaa QaE QQ Qac QJ Qab Qcv Qb8y Qyr QcQQ QcQP QjQ Qb3O Qmk QjI Qb0T QoL QaL QaQ QN Qar Qau QaT Qae QbA Qa0 QcI Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiIO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YbC s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(J&Cap)Before After Slot T K Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YeaT(Yh guestFn_jdel)s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)as[Early|(en&fin&rv&At&Ev&Ft&Pen&Te&_&Fields&_&hp&next&H&Hen&Aln&Span&BG&TG&_&_&De&Be&Jf)].
{ exact(conj(YiIJ bs tx msg fence first s t Links Early Dom Byte) (f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0&_&_&_&_&_&Lim&_&TF&FM&Top&Fit&Bs&Ts&_).
assert(Se:Yj en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:Yaw en).
{ refine(YOt s en bs tx msg fence first hp next base log YP 0 R H Hen(proj1 Span)(or_intror(conj Before After))(or_introl Own)BG TG De Be(N.le_0_l _)(or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h&outer&Ptr&Val&Rs).
change(Yj en tx 32=Word(Yq outer))in Val.
assert(A:tab=Yq outer)by congruence;subst tab.
unfold Yn in Ptr;rewrite Hen in Ptr;injection Ptr as<-.
assert(Target:exists h q,Yn en h/\Yq q=Yq outer/\YaR en h q)by(exists next,outer;auto).
assert(Pres:Ycc s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Yrg s bs tx msg fence first extra base Rt R)as Both.
apply(YdZ en bs tx msg fence first both extra(fun b len I=>or_introl I)).
refine(YW8 s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After(or_intror Own)_ _ De Be(fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(Yf0Y en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(Ywu en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,YZ s bs tx msg fence first X ->forall b len a,X b len ->w2n tx<=w2n b ->YA b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybo en tx _ _ spec Tx Member)as(pre&item&post&Fresh& ((_&Sl) &_)).
change(Yj en tx 32=Word(Yq item))in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=outer)by(apply(Ya8 en h2 next item outer Rd(proj1 Rs));congruence).
subst item;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Clear b len c k O Hit);unfold YA,YU in*;lia.
- destruct Rx as(h3&_&_&_&P3&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in P3;rewrite H in P3;injection P3 as<-.
destruct(Bounds b len O)as(_&_&End);apply Jf;unfold YA in C;lia. }
assert(P:Yn t next).
{ change(Yn(Yl t)next);rewrite Ft;change(Yn fin next).
unfold Yn;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
split.
2:{ unfold Yj;apply(Keep base R tx 72);[left;right;auto|lia|].
unfold YA;rewrite Yo by(pose proof(w2n_lt h0);lia);lia. }
split.
- apply(Ycb fin t Ft).
exact(Yf18 en fin bs tx msg fence first base spec _ rv Pen ltac:(left;left;left;auto)ltac:(left;right;auto)L Member Se Me Te Ev).
- split;[|split;[|split]].
+apply YMS;split.
*intros a Hi;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c&len&Seg&C0);pose proof(Yjf en next outer c len Rs Seg);unfold YA in C0;lia.
*split.
-- intros k I;exact(YbP k _(YbL k 10)(Yh guestFn_jdel)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run).
-- split;[exact Dom|].
intros low(h&Ph&Rg);unfold Yn in H;rewrite H in Ph;injection Ph as<-.
exists next;split;[exact P|lia].
+exact(Yfa s fin t bs tx msg fence first(Yfa s en fin bs tx msg fence first Pres Del) (Ya3 fin t bs tx msg fence first Ft)).
+intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia)C).
+refine(Yhg s en t tx msg(YgVA s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf)_).
refine(Yhg en fin t tx msg _(YgP fin t tx msg Ft)).
exact(YgV9 en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen(Del base Pen)Member ltac:(intros sp[->| ->];cbn;lia)Se Me Te(or_intror Ev)).
Qed.
End QcQR.
Module QcQS.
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
Import QaC QbZo Qb3 QbgK QZ QT Qd8 Qaa Qey QQ Qa9 Qyr QcQQ QaL QN Qar Qay Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiIP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Yal bs tx ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(Lo&Hi)Key Run.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(YjL s t(YD bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YA in C;try lia.
assert(O:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold YU in Away;lia. }
split.
2:{ unfold Yj;apply W;rewrite Yo by lia;lia. }
split.
- refine(YOt s t bs tx msg fence first hp hp _(YD bs)64 0 R H T(N.le_refl _) (or_intror(conj Lo Hi))ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+apply YMS;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+exact(Y1t s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay T Al(conj(N.le_refl _)Lim)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B Keep).
+intros owns Rt b len O Lb a C;apply W;unfold YA in C;lia.
+exact(YgT1 s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End QcQS.
Module QcQT.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qb94 QbgK QZ QT Q70 QU Qaa QQ Qcv Qb96 QcQQ QjQ QDj QaL Qay1 QaQ QN Qar Qau Qbjb QqV Qay QaT Qae Qa0 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiIQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:let key:=YD bs in mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->w2n key+59<=w2n tx ->Yj s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros key M R Links Gap Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&Top&Fit&Bs&Ts&_&Tx&_&Group&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(Rows spec Member)as(h&r&Ptr&Val&Tr).
change(Yj s tx 24=Word(Yq r))in Val.
assert(A:Yq r=tab)by congruence.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YEH _ _ _ 2%nat spec Tx eq_refl)as(q&AtQ& (_&Eq) &Width&_).
change(Yj s tx 24=Word(Yq q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(Ya8 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(Yav r=52)in Width.
assert(Q:Yf1T s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(Ygpx s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:Yaw t).
{ exact(Yf1a s t bs tx msg fence first base false spec tab key(n2w 1)ret R ltac:(left;left;left;auto)ltac:(left;right;auto)Links ltac:(discriminate 1)Member Slot M T K V(or_introl Q)Run). }
assert(Post:forall extra,YZ s bs tx msg fence first extra ->YZ t bs tx msg fence first extra/\ (forall b len a,extra b len ->YA b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(Yf1V s t bs tx msg fence first spec tab key(n2w 1)ret both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)M(Yrg s bs tx msg fence first extra base Rt R)Member Q Slot T K V Run)as(Fin&Keep&_).
split;[exact(YdZ t bs tx msg fence first both extra(fun b len I=>or_introl I)Fin)|].
intros b len a O;exact(Keep b len a(or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold Yj;apply(proj2(Post base R)tx 72);[left;right;auto|unfold YA;rewrite Yo by lia;lia]. }
refine(conj L(conj _(conj(fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(YpM s t hp ret M H Al Lim Run)as(Keys&top&P&_&Grow).
apply YMS;split.
+rewrite<-A in T;exact(YMN s t hp r key(n2w 1)ret(proj1 Tr)H Lim M T K V Run).
+split;[intros k I;apply Keys;cbn[YxK map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
exists top;split;[exact P|lia].
- intros X G b len O _ a;exact(proj2(Post X G)b len a O).
- split.
+unfold Yj;apply(proj2(Post base R)fence(w2n first-w2n fence));[right;auto|].
unfold YA;rewrite Yo by lia;lia.
+intros _;destruct(proj1(Post base R))as(_&_&_&_&_&_&_&_&_&_&_&_&B&D&_).
split;apply(proj1(proj2(L bs tx B D)));cbn;auto 10.
Qed.
End QcQT.
Module Qup.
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
Import QaC Qbje Qgf QT QT4 Qb0c Qdw QaE QQ QJ QcQQ QcQR QcQS QcQT QcQO QYO QaL QN QG Qay QEJ Qcu.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Definition YiIR {F}(start:state 64 F):Prop:=forall en t bs pl rows n bo arr tx log builder msg fence first ret,reached QG.entry_call start clear_storage en ->mapped en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->YbC en log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->Y34 bs tx msg fence first en t.
Theorem YiIS input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YiIR(set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links(J&Cap)Before After Run.
pose proof R as(h&_&_&_&_&_&Lim&BL&TL&MF&Ff&Fh&Bs&Ts&_).
set(key:=YD bs).
destruct(Ygq0 input ctxt s0 k en clear_storage en bs tx log D Root(reached_root _ _)Bs Ts J BL)as(Buf&Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply YlJ;lia).
refine(proj1(YiIN bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu((Lu&_&Pu&_) &Cell)Eval _.
pose proof(Pu(YS bs pl rows n bo arr tx log builder fence first)R)as Ru.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tu&_).
pose proof(proj1 M)as Code.
pose proof(Ynz en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(Y2X en u tx Code At Tu)as(tab&arg&_&Field&T&K&V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia)At)as Key.
exact(YiIQ u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia)Field T Key V Eval).
- refine(YiIP u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu(conj Low(N.le_trans _ _(w2n tx)Gap ltac:(lia)))_ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(YZf en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
refine(YiIO u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After(eq_trans Cell Slot)Tab Arg Eval).
split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End Qup.
Module QTX.
Import Base Classical.
Import words.
Import panSem.
Import QaL QbA Qcv Qgy Qcu Qa0 QaT Qay QaK QcI Qau.
Open Scope N_scope.
Import ListNotations.
  Lemma Yvx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->w2n(YD bs)+59<=w2n tx ->Yd2 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&B&T&_&Bind&_&Group&_).
destruct(Links bs tx B T)as(Order&Fields&Block).
assert(Row:forall spec,List.In spec tx_rows ->exists item,Yao s tx(record_offset spec)(Yq item) /\ YaR s hp item/\Yav item=record_key_size spec).
{ intros spec I.
destruct(Ybo s tx tx_rows fresh spec Bind I)as(pre&actual&post&Ord&Slot&Width&_).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top&r&H&V&Tr).
assert(E:actual=r)by(apply(Ya8 s hp top actual r Ready(proj1 Tr));pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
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
End QTX.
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
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qbw Qbi5 QgW QbYA QE2 QbcK QbgK QT QU Qan QSf Qah Qgy QQ Qdc Qac Qai QRe QJ QaW QTX Qfn QnN QY QaL QN Qte QG Qay Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YiIT input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let opt:=Yh guestFn_get_account in reached QG.entry_call start opt en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw t/\YgiQ en t/\YsK en t bs tx msg fence first/\YgP2 en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yvx en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(YgnK input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv D Root U P(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))Key New Floor Run Time)as(((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt) &Pass&Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto. }
split;[|exact(conj Pass Rec)].
destruct(YlT en bs tx msg fence first target New(proj2(proj2 Ix)))as(TK&_).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd7Z input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite YwG in Site,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd8 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(YoG en e tx 8 20 target eq_refl TK)as Tk.
pose proof(reached_trans _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(YaP _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(YiT en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(YgYF input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite P0;exact(YMm en t p rv Me P0 Whole).
*apply(YtR en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(YfXt en t low rv(proj1 Me)A Whole).
Qed.
End QcQU.
Module QcQV.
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
Import QjC QLn QgW Qbvc QGC QdU QE2 QbgK QT QU Qan Qah Qvg Qni Qgy QQ QbO Qac Qai QJ Qaj QcOh QTX QcQU QY QaL QN Qdm QG Qay Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiIU input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let opt:=Yh guestFn_get_account in reached QG.entry_call start opt en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->Ya en(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw t/\YgiQ en t/\YsK en t bs tx msg fence first/\YfV en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yvx en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
assert(Q:YiDX en bs tx target).
{ destruct New as[S|N];[now left|right;exact(YlT en bs tx msg fence first target N(proj2(proj2 Ix)))]. }
pose proof(proj2(YiDY input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(YiIT input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Floor Gap R Links Key Made Run Time)as(L&H&Pass&_).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
assert(Mode:Yec en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2 Ix))Mode)as(Tx&Bl).
split.
2:{ exact(conj(YgiS input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target D Root(path_mapped _ _ _ _ Map Root)R Tx Key U P Run Time) (conj(YhDA input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv D Root U P Ix Key(or_introl Sep)Floor Run Time)Records)). }
assert(Post:Ybw t bs pl rows n bo arr tx log builder msg fence first).
{ refine(YNH input ctxt s0 k opt en en t rv(fun u=>Ybw u bs pl rows n bo arr tx log builder msg fence first)D Root(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))_ _ _ _ Run).
- intros u w Frame L.
exact(Yeg u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&L)Heap.
exact(Ysn u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(Yft4 input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Root At)U P ltac:(lia)L Floor(Ad target Key)Sep Body). }
destruct Post as((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto.
Qed.
End QcQV.
Module Qum.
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
Import QgW QT QU Qan Qni Qai QJ QcQV QcQO QaL QN QG Qay Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiIV {F}(start:state 64 F)lower:=forall en t target rv bs pl rows n bo arr tx log builder msg fence first,reached QG.entry_call start(Yh guestFn_get_account)en ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->Ya en(strlit "addr")target -> (YcL bs target \/Yci en bs tx msg fence first target) ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y34 bs tx msg fence first en t.
Lemma YiIW input ctxt s0 k lower bound:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=bound ->YiIV start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(QcQV.YiIU input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Floor Gap R Links Key New Run(N.le_trans _ _ _ Le Time))as(L&H&Pass&C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End Qum.
Module QcQW.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QfR Qct QLn QbjI QbFJ QbbG Qb3 QbgL QbbH QXO QZ QT Q70 QU Qdw Qaa QaE QQ Qac QJ Qyr Qb96 QcJz QcH2 QjQ Qb3O QkQ QaL QaQ QN Qar Qau QaT Qae Qa0 Qcu Qbjc QgW Qb94 Qni.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition journal_row(codeWrite:bool):=if codeWrite then Y67 else Build_record_table 16 20 24 32.
Definition YiIX {F}(s:state 64 F)bs tx msg fence first key(codeWrite:bool):Prop:=if codeWrite then(exists owns,YZ s bs tx msg fence first owns/\owns key 32) /\ (forall a,YcJ key 32 a ->YA key 32 a)else YcL bs key \/Yci s bs tx msg fence first key.
Lemma YiIY {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YiIX s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbC s log ->Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yaw t/\Ycc s t bs tx msg fence first/\YfV s t tx msg/\ YFz s t bs tx msg fence first/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After(J&Cap)Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEt(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yn en next)by(unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,YZ s bs tx msg fence first X ->X log YP ->YZ en bs tx msg fence first X).
{ intros X Xs O;refine(YW8 s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0&os&fs&ws&Ptr&_&_&Bl&Tx&Fm&Mf&Fh&Bs&Ts&_&_&_&_&_&Bounds).
assert(L:Yaw en).
{ refine(YOt s en bs tx msg fence first hp next base log YP 0 R H Hen(proj1 Span) (or_intror(conj Before After)) (or_introl Own)BG TG De Be(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In(journal_row codeWrite)tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:Yj en tx(record_offset(journal_row codeWrite))=Word tab).
{ pose proof R as(h1&_&_&_&H1&_&_&_&T1&F1&F2&F3&_).
unfold Yn in H1;rewrite H in H1;injection H1 as<-.
rewrite<-Slot;unfold Yj;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row Y67];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite)Member)as(hr&r&Pr&Sr&Tr).
change(Yj en tx(record_offset(journal_row codeWrite))=Word(Yq r))in Sr.
assert(A:Yq r=tab)by congruence.
unfold Yn in Pr;rewrite Hen in Pr;injection Pr as<-.
assert(Entries:Ycc s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both(Yrg s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(YdZ en bs tx msg fence first both extra(fun b len I=>or_introl I)P). }
assert(Undo:Yf1T en tab key).
{ destruct codeWrite.
- destruct Input as((X&Rx&O) &Q).
exact(Yf1Z en tab key(Yf0V en tab key(YgpZ en bs tx msg fence first X tab next r key(Entries X Rx)O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen(proj1(L bs tx Bs Ts))_ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(Ycf s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(Ycb fin t Ft).
refine(Yf1a en fin bs tx msg fence first base false(journal_row codeWrite)tab key value rv Pen ltac:(left;left;left;auto)ltac:(left;right;auto)L ltac:(discriminate 1)Member Se Me Te Ke Ve(or_introl Undo)Ev). }
assert(Post:forall extra,YZ s bs tx msg fence first extra ->YZ fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(Yrg s bs tx msg fence first extra base Rt R))as P.
destruct(Yf1V en fin bs tx msg fence first(journal_row codeWrite)tab key value rv both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P Member Undo Se Te Ke Ve Ev)as(Fin&_).
exact(YdZ fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YTu fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+pose proof Pen as Re.
refine(Yhg s en t tx msg(YgVA s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(Yhg en fin t tx msg _(YgP fin t tx msg Ft)).
refine(YgV9 en fin bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab rv Re(Post base R)Member ltac:(intros spec[->| ->];destruct codeWrite;cbn;lia)Se Me Te _).
left;exists key,value;auto.
+split.
*intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value a M R Before After J Cap Member Slot T K V(reached_root _ _)Run(ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj(or_introl Low)C))))))).
*exact(YfY6 _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value M R Before After J Cap Member Slot T K V(reached_root _ _)Run).
Qed.
End QcQW.
Module QcQX.
Import QaT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qct QbjA QbgK QZ QT QU Qdw QaE QQ Qac QJ QcQW QcQO QjQ QkQ QaL QN Qar QqV Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiIZ {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YiIX s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbC s log ->Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y34 bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(YiIY s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret M R Links Input Before After Names Slot T K V Run)as(Lt&Pass&Records&W&High).
refine(conj Lt(conj(YMS s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal&Cap).
destruct R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEt(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit Journal Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byt&_).
destruct(YpM en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys&top&P&_&Grow).
split;[exact High|].
split.
+intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[YxK map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yn in H;rewrite H in Ph;injection Ph as<-.
exists top;split;[unfold Yn;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.
Lemma YiIa {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam origin bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YgpI origin s bs tx msg fence first key -> (forall a,YcJ key 32 a ->YA key 32 a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbC s log ->Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y34 bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key/\len=32)).
pose proof(Hash base Orig)as Both.
refine(YiIZ s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M(YdZ s bs tx msg fence first both base(fun b len I=>or_introl I)Both)Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
Qed.
End QcQX.
Module QcQY.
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
Import QOh Qlt Q3W Q7c Qt4 Qbzk QZ Qaa Qao QfI QbF QgR QcQB QcQA QaS QeK QlS QN Qru Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiIb {F}(en mid:state 64 F) (child:word 64):= (forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\ (forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k).
Lemma YiIc {F}(en mid:state 64 F)child(rec:word 64):YH child ->w2n rec<=w2n child -> (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory en a) -> (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->YiIb en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply YMJ;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.
Lemma YiId(en mid:T)child parent prev rest bs tx msg fence first: (forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcC en p r) ->YiIb en mid child ->memaddrs mid=memaddrs en -> (forall low,YaK low(globals en) ->YaK low(globals mid)) ->Yfk en mid bs tx msg fence first -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YhK8 en mid p) ->pop_transfer en mid parent prev rest bs tx msg fence first/\ forall p r,List.In(p,r)rest ->forall b len,YeP mid p b len ->YeP en p b len.
Proof.
intros Pack(High&_)D Grow Pass Park.
destruct(Pack parent prev(or_introl eq_refl))as(Fr&Low&Full).
assert(Span:YUk en en mid parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(Yfg en parent prev Full)as Pair.
destruct(Yf7s en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YKS en parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Both:forall p r,List.In(p,r)rest ->forall b len,YeP en p b len<->YeP mid p b len).
{ intros p r I b len.
destruct(Pack p r(or_intror I))as((_&Roof&_) &Base& (tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_&Order&_)).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yj mid p 136=Yj en p 136).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hdr:forall i,List.In i[32;40;48;80] ->Yj mid tab i=Yj en tab i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yo by(pose proof(w2n_lt p);lia);lia. }
split;[exact(YC2 mid en p tab b len(eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|exact(YC2 en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.
Lemma YiIe(x en:T)root stack child rec parent prev rest bs tx msg fence first:nested_frames root stack((child,rec)::(parent,prev)::rest) ->Yzu x((parent,prev)::rest) ->YkO x en ->pop_transfer x en parent prev rest bs tx msg fence first ->forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcC en p r.
Proof.
intros N Pack(High&_) (Full& (D&Grow&W&Park) &_)p r I.
destruct(Ymt _ _ _ _ _ N p r I)as(L&Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as<- <-;exact(Yoi x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(Yf8A x en root stack0 parent prev rest hp NP(fun a b J=>Pack a b(or_intror J))H D Grow _(fun a b c len J=>Park a b J c len)p r I).
intros a A;apply High;change(w2n Yy)with scratchStart.
destruct(YaM _ _ _ NP)as(((P&_) &_) &_);lia.
Qed.
End QcQY.
Module QcQZ.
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
Import QcQM Qlt Qbgj QbjB Q7c Qb3 QbjE Qbzk QZ QT QU Qcw Qaa Qao QbAd QaG QQ QJ Qaj QEP QcQY QeK QlS QnA QN Qar Qbs Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition publication_frame {F}(en mid:state 64 F)child message bs tx msg fence first(frames:list(word 64*word 64)):=forall x y rv hp len key,reached Qcw.finish_body en(Yh guestFn_set_code)x ->table_heap_frame en x hp(Yac hp(len+n2w 8)%w) ->mapped x ->YE x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->Yj x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yj x message 32=panSem.Word key -> (w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->Ycc en x bs tx msg fence first ->Yaw x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y ->Yj y msg 32=Yj x msg 32/\YiIb x y child/\Yfk x y bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->forall b len,YeP en p b len ->forall a,YA b len a ->memory y a=memory x a) /\ Yj y child 160=panSem.Word(n2w 0) /\Yaw y.
Lemma YiIf(en mid:T)child message bs tx msg fence first frames:mapped en ->YE en child ->YH child ->Ycx en bs tx msg fence first frames ->Yaw en ->returned_deposit en en mid child message ->publication_frame en mid child message bs tx msg fence first frames ->Yj mid msg 32=Yj en msg 32/\YiIb en mid child/\Yfk en mid bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->YhK8 en mid p) /\ Yj mid child 160=panSem.Word(n2w 0) /\Yaw mid.
Proof.
intros M A Fr(owns&R&Seg)Links Ret Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgpP en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZq en c x child _ _ Fr Fee Heap)as Step.
destruct(YgpL en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YE x child)by(unfold YE;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
assert(Pass:Ycc en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y8u en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass(Yut en x bs tx msg fence first owns _ _ R Step Links)Body MG D B)as(Target& (Wy&Ky) &Reg&Park&Flag&L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold Yj in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&Room&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply YMJ;auto].
+intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(Yjg y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
+split.
*intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
*split;[unfold Yj;now rewrite Mem|exact(YIh y mid MG D B L)].
Qed.
End QcQZ.
Module QcQa.
Import Qup QcQP Qum QgW Qni Qay QcQX Qdw Qac.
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
Import QaC QZ QT Qcw Qan Qaa Qao QQ QJ QaW Q28 QcQZ QcQO QeK QY QaL QN QG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Lemma YiIg {F}(start en mid z:state 64 F)result child message bs pl rows n bo arr tx log builder msg fence first frames:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(result,z) ->YiIV start(clock z) ->YiIR start ->w2n(YD bs)+59<=w2n tx ->YbC en log ->(exists floor,YbV bs tx log bo arr floor) ->YH child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Ycx en bs tx msg fence first frames -> (exists key,Yj en message 32=panSem.Word key/\ w2n child+280<=w2n(message+n2w 32)%w/\Yci en bs tx msg fence first key) ->publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names(floor&Before&Bo&Arr&Tx&_)Fr(sp&Sp&Bound)R(owns&Rt&Seg) (addr&Target&Above&Held)x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(YaP _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as Rx.
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:YcL bs key \/Yci x bs tx msg fence first key)by(right;exact(Ycf en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:Y34 bs tx msg fence first x y).
{ refine(YiII bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv(clock z)Mx Rx Links Code Len Addr(Yfqk start x M Base(reached_trans _ _ _ _ _ _ Reach At))Low Run Time _ _).
2:{ intros b u v w hash[->| ->]Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu&_&Pu&_) &_).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ At Hit))Low Gap(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx)Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(Ycf x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu&_&Pu&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
refine(YiIL bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+intros i j r tab value Site Mi(Li&_&Pi&_)Slot T K V Ev.
refine(YiIZ i j false bs pl rows n bo arr tx log builder msg fence first tab key value r Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
*destruct Readable as[S|N];[now left|right].
exact(Ycf u i bs tx msg fence first key Pi(Ycf x u bs tx msg fence first key Pu N)).
*exact(Ymv Qcw.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))Names).
+intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li&_&Pi&_).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r(reached_trans _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(Ymv Qcw.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }
intros u v w tab desc hash Hit Mu((Lu&_) &Hash)Q T K V Slot Body _.
refine(YiIa x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w Mu Rx Lu Hash Q Before ltac:(lia)_ Slot T K V Body).
exact(Ymv Qcw.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At Hit)Names). }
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
rewrite<-Zero;unfold Yj;apply Mem;assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia.
Qed.
End QcQa.
Module QcQb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjk QQ Qab QaS Qm1 QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiIh {F}(en sn mid:state 64 F):mapped en ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->memaddrs mid=memaddrs en/\ forall low,YaK low(globals en) ->YaK low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite<-(f_equal globals Eq:globals sn=globals en)in A.
refine(YNG YcA sn mid low _(proj1 Ms)_ _ _ A Run Logic.I);vm_compute;reflexivity.
Qed.
End QcQb.
Module QcQc.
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
Import QcQJ QcQB QcQ5 QeK QlS QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiIi(en mid:T)parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first -> (forall p r,List.In(p,r)rest ->forall b len,YeP mid p b len ->YeP en p b len) ->Y8h en parent prev rest bs tx msg fence first ->YiI8 en bs tx msg fence first ->Y8h mid parent prev rest bs tx msg fence first/\ YiI8 mid bs tx msg fence first.
Proof.
intros(Full& (_&_&Keep&_) &Pass&_)Back((owns&R&Seg) &Log) (X&RX&Bs&Tx&Msg).
destruct(YiHP en mid parent prev Full Keep)as(H&Slot&Tab&Vec).
split.
2:{ destruct(Pass X RX)as(Y&RY&Sub).
exists Y;exact(conj RY(conj(Sub _ _ Bs)(conj(Sub _ _ Tx)(Sub _ _ Msg)))). }
split.
- destruct(Pass owns R)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p r I b len Part.
assert(Old:YeP en p b len).
{ destruct I as[E|I];[injection E as<- <-|exact(Back p r I b len Part)].
destruct Full as(tab&k&n&o&cap&z&w&Pub&_).
refine(YC2 en mid parent tab b len Pub H _ Part).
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
End QcQc.
Module QcQd.
Import QTB.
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
Import Qcl Qadg Qcw Qr6.
Local Opaque evaluate Yi.
Local Example finish_lexical_closure:forallb(YaG YdCo Ynd)(functions guestAst)=true/\ forallb(YaG(fun _=>false)Ynd)(functions guestAst)=true/\ excludes_site(fun _=>false)Ynd Qcw.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiIj {F}(en s:state 64 F):code en=Yi ->reached Qcw.finish_body en Yef s ->lreach Qcw.finish_body en Yef s.
Proof.
intros C At;destruct finish_lexical_closure as(M&G&R).
exact(YOy _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End QcQd.
Module QcQe.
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
Import Q07 Qt4 QcM QiV QZ QU Qcw Qr6 Ql8 Qaa Qao QbR QaG QaP QQ QP5 Qzs Qef Quz Qto Qcp QJ Qab QcQd QN SiteTracker Qa3 QdY QJ7 Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiIk {F}(en:state 64 F)child parent:=YqJ en child/\ (forall ds a,lreach Qcw.finish_body en Yef ds ->memory ds=memory en ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp,Yn a hp/\w2n hp<=scratchStart).
Definition YiIl {F}(en:state 64 F)parent:=Yg1 en parent/\Yj en parent 216=panSem.Word(n2w 0) /\ exists hp,Yn en hp/\w2n hp<=scratchStart.
Lemma YiIm {F}(start x en:state 64 F)child rec parent prev rest hp:YbX start x ->YaI x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->YH parent ->w2n child<=w2n parent ->Yn x hp ->w2n hp<=scratchStart ->YkO x en ->YiIl en parent.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&Park&_) (A&B&Ch) (Zero&_)Fr Above Ptr Limit(High&Keys&_&Grow).
pose proof(proj1 Ex)as(E&R&_&Pl).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply High;change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(YfRp x en child parent prev rest Pl Above Pk _ _)).
+intros i I;apply Copy;cbn in I;lia.
+intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow(w2n hp) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit))))as(h&H&_&L).
exists h;exact(conj H L).
Qed.
Lemma YiIn {F}(en s v:state 64 F)child parent prev p empty:mapped en ->mapped s ->reached Qcw.finish_body en Yef s ->YH child ->YH parent ->w2n child<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s=Yl(YfL en parent prev) ->YiIl en parent ->YiIk en child parent -> (p=Yke \/p=YlQ) ->evaluate(p,s)=(None,v) ->forall i,Ynv i ->Yj v parent i=Yj s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame(Pl&Zero&hp&Ptr&Lim) (Ready&Merge)Which Run.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal(@memaddrs _ _)Frame).
assert(Byte:be s=be en)by exact(f_equal(@be _ _)Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal(@globals _ _)Frame:globals s=globals(YfL en parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:Ya6 s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b&h&cap&fp&top&P).
exists b,h,cap,fp,top;unfold Yj;rewrite Mem,!K by discriminate;exact P. }
assert(Room:YrO s parent prev)by(left;unfold Yj;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:Yn s hp)by(unfold Yn;rewrite K by discriminate;exact Ptr).
refine(YfRi s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(Yfrq s a child parent Ms Ch Fc Fr Above(Yfrr en s child Mem Dom Byte Ready)Call).
- refine(YfRj s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a(YiIj en s(proj1 M)At)Mem Call).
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
Import QcQY Qbzu Qbzv QZ Qao QfI QP5 Qef Qto Qab QcQc QcQe QcQJ QcQB QcQI QB8 QlS QN Qa3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition deposit_effect {F}(en mid:state 64 F)child parent prev rest bs tx msg fence first:=YiIb en mid child/\ pop_transfer en mid parent prev rest bs tx msg fence first/\ forall p r,List.In(p,r)rest ->forall b len,YeP mid p b len ->YeP en p b len.
Lemma YiIo(en mid x:S)child parent prev rest bs tx msg fence first:YH child ->YH parent ->w2n child+280<=w2n parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->Yl x=Yl(YfL mid parent prev) ->YiIl en parent ->YiV en parent ->YGM en parent prev ->Y8h en parent prev rest bs tx msg fence first ->YiI8 en bs tx msg fence first ->YiV x parent/\YGM x parent prev/\YcC x parent prev/\ Yg1 x parent/\Yj x parent 216=panSem.Word(n2w 0) /\ Y8h x parent prev rest bs tx msg fence first/\YiI6 x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap((High&Keys) &Transfer&Back)Eq((b&sp&cap&fp&top&W) &Z&_)Fit Log Res Roots.
destruct(YiIi en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm&Root).
destruct(YiIA mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx&Own).
pose proof Transfer as(Full& (D&Grow&Cells&_) &_).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->Yj x parent i=Yj en parent i).
{ intros i I;unfold Yj;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold YiV,Ybk;rewrite !Keep by lia;exact Fit|split].
- refine(YhKU en x parent prev _ Log);intros;apply Keep;lia.
- split.
+refine(Yoi en x parent prev Full(eq_trans(f_equal memaddrs Eq)D)_ _).
*intros l A;destruct(Grow l A)as(h&H&B).
exists h;rewrite(f_equal globals Eq:globals x=globals(YfL mid parent prev)).
cbn[YfL set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
*intros;rewrite Mem;now apply Cells.
+refine(conj _(conj(eq_trans(Keep 216 ltac:(lia))Z)(conj Rx(Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(YfL mid parent prev)).
cbn[YfL set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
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
Import QaC QfR Qb3 Qbgb QP5 Qe8 Qji Qab QTX QaL QN Qay QaT Qae QcI Qcu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiIp {F}(en:state 64 F)bs tx msg fence first:=exists pl rows n bo arr log builder,YeT en bs pl rows n bo arr tx log builder msg fence first.
Lemma YiIq(en x:S)parent prev bs pl rows n bo arr tx log builder msg fence first:Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->w2n(YD bs)+59<=w2n tx ->Yl x=Yl(YfL en parent prev) ->YiIp x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
set(u:=YfL en parent prev).
assert(U:Yaw u).
{ intros b t B T;unfold u,YfL in B,T;cbn[set_global set_globals globals]in B,T;rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order&Fields&Block).
assert(Keep:forall h,Yn en h ->Yn u h).
{ intros h H;unfold Yn,u,YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h&r&H&Slot&Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(Yid en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h&r&H&Slot&Tr&W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(Yid en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YS bs pl rows n bo arr tx log builder fence first).
exact(Ya3 u x bs tx msg fence first Eq O(proj1(YgjM en parent prev bs tx msg fence first)O R)). }
exists pl,rows,n,bo,arr,log,builder;split.
- exact(Yvx x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycb u x Eq U)Gap).
- split.
+exact(Yi1X x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1X x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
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
Import Parameters.
Import SourceSemantics.
Import Qbc9 Qb3 Qbzu Qbzv QZ Qao QfI QaG QQ Qto Qcp QcQE QcQF QcQG QcQA QcQD QB8 QlS QN Qa3 Qbc8 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Lemma YiIr(x s t:S)ev rec rest r hp:mapped s ->YH ev ->Ya6 s ev rec ->Yn s hp ->w2n hp<=scratchStart ->YiV s ev ->YGM s ev rec ->YcC s ev rec ->YiI0 x s rest -> (forall p q,List.In(p,q)rest ->forall b len,YeP x p b len ->w2n b+len<=scratchStart) ->evaluate(YJG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUk x s t ev rest/\forall bs tx msg fence first,Ycc s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act&Cur& (empty&Emp) &Stack).
destruct(YgXd s t r ev empty(proj1 M)Act Emp Run Flow M)as(u&z&Mu&G&Du&Bu&Clear&Push&End).
assert(Slots:forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J;apply YfRE;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:Ya6 u ev rec).
{ split;[unfold YE;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:YiV u ev)by(unfold YiV,Ybk in*;rewrite !Slots by tauto;exact Fit).
assert(Lu:YGM u ev rec)by(refine(YhKU s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(YiHr s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(YiHu ev rec a i Fr A);cbn in I;lia. }
pose proof(YiHx x s u ev rec rest hp Fr Full Ptr Hi Old(YiHt s u ev rec Pre))as Span.
destruct(YiHz x s u z[Var Local(strlit "av")]ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)as(Heap& (D&Grow&W&Park) &Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold YUk;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z), (f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(Yfa s z t);[apply(Yfa s u z)|].
+exact(proj2(proj2(proj2 Pre))_ _ _ _ _).
+apply Pass.
+exact(Ya3 z t _ _ _ _ _ End).
Qed.
End QcQh.
Module QcQi.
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
Import Qb3 QJN Qbzz QbbW QA9 QU QC0 QXn Qye Ql8 Qao QfI Qql QUA QQ Qzs Qto QcQh QcQH QcQG QcQA QeK QlS QN Qar QbAE Qbc8 Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiIs(s c:T)child ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Y1V s ev rec ->YcC s ev rec ->Ycx s bs tx msg fence first[(ev,rec)] ->Ykp s bs tx msg fence first ev ->evaluate(Ydl,s)=(None,c) ->Yj c msg 32=Yj s msg 32/\Y1V c ev rec/\YcC c ev rec/\ exists hp stop,Yn s hp/\Yn c stop/\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(YBT s _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
destruct(Yf66 s c h M Ptr Al Limit Run)as(stop&H&_&Span).
change(w2n h<=scratchStart)in Limit.
destruct(YfyX s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia)Space)as(Log&Base).
pose proof(YgVe s c child ev rec bs pl rows n bo arr tx log builder msg fence first[(ev,rec)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold Yj;apply W;left;left;left;left;right;right;left.
unfold YA;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(YhKd s c ev rec h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(YiI3 s c ev rec Ready(pre_keys Ydl s c None(proj1 M)ltac:(cbn;tauto)Run)_ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.
Lemma YiIt(s t:T)p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Y1V s ev rec ->YcC s ev rec ->Ycx s bs tx msg fence first((ev,rec)::rest) ->Ykp s bs tx msg fence first ev -> (p=YlQ \/p=YAi) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yj t msg 32=Yj s msg 32/\YiHc s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full(owns&R&Seg)Space Which Run Flow.
assert(Arms:exists tail,p=Seq Ydl tail/\(tail=YuQ \/tail=YJG)).
{ destruct Which as[->| ->];[exists YuQ|exists YJG];split;auto;reflexivity. }
destruct Arms as(tail& -> &Cases).
destruct(Yqs Ydl tail _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
assert(Chain:Ycx s bs tx msg fence first[(ev,rec)]).
{ exists owns;split;[exact R|];intros p q[Eq|[]];apply(Seg p q);now left. }
destruct(YiIs s c child ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Gap Ch I Ready Full Chain Space Merge)as(Target& (St&Fit&Log&Zero) &Fc&hp&top&Ptr&H&Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,YeP s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h&_&_&_&Hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:YiI0 s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold YA in A.
exists top;split;[exact H|change(w2n Yy)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,YeP s p b len ->w2n b+len<=scratchStart)by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(YI _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\YUk s c t ev rest/\forall bs tx msg fence first,Ycc c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(YiI1 s c t YuQ ev rec rest r top(or_intror eq_refl)Mc Fr Low Room St H(proj2 Span)Zero Fit Log Fc Old Roof Tail Flow).
- exact(YiIr s c t ev rec rest r top Mc Fr St H(proj2 Span)Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap&End&Pass).
split.
{ pose proof R as(h&_&_&_&P&_&_&_&_&_&MF&FH&_).
unfold Yn in P;rewrite Ptr in P;injection P as<-.
rewrite<-Target;unfold Yj;apply Heap;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _(conj End(conj _(Pass _ _ _ _ _)))))))).
- unfold YUk;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End QcQi.
Module QcQj.
Import SiteTracker.
Import Qcl.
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
Import QZ QU QPZ Qjk Qcw Qr6 Qcq Qc1 QrP QP5 QJ Qab Qbv QN.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Local Opaque Yi.
Lemma YiIu {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->exists x u,eval s e=Some x/\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yl t=Yl u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
  Theorem YiIv {F} (s t:state 64 F)child rec parent previous msg result:code s=Yi -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjd s rec parent previous(n2w 2)msg ->evaluate(finish_body,s)=(Some result,t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->exists en mid,lreach finish_body s YcA en/\ Yl en=Yl s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")msg/\ evaluate(YcA,en)=(None,mid) /\ Yj mid rec 8=panSem.Word previous/\ exists u last,reached finish_body s Yef u/\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")msg/\ Yl u=Yl(YfL mid parent previous) /\ evaluate(Yef,u)=(Some result,last) /\ Yl last=Yl t/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56).
Proof.
intros Code Flow Rec Child(Parent&Prev&Kind&Msg)E Out.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
pose proof(SiteTracker.lr0 finish_body s)as Path.
destruct(YiIu _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YiIu _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YiIu _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YiIu _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFv st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybs s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybs s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybs s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybs s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YiIu _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Site:lreach finish_body s YcA entry)by(exact(lrs _ _ _ _ _ _ Path(l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with YcA in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(YcA,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v& ->)|(v& ->)].
- exact(YbM9 _ creation_prefix_returns _ _ _ Pre).
- exact(Yf1C entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).
pose proof(reached_child _ _ _ _ _ _(Yaa _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymr(strlit "rec")YcA eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymr(strlit "parent")YcA eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbNW _ _ _ rest mid _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbNW _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>pose proof(proj2(Yb6B ds last _(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Code)Dispatch))as G;assert(DoneFrame:Yl t=Yl last)by congruence;pose proof(f_equal(@globals 64 _)DoneFrame:globals t=globals last)as DoneG;rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>exact(Ym0 _ _ _ _(QU.Ybh ps _ _(n2w 8)Rm)Read)end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold Ya;cbn[set_kvar set_global set_globals locals];lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ymr key YcA eq_refl _ _ _ Pre I)end;unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcQj.
Module QcQk.
Import SiteTracker.
Import Qbv QbRh.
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
Import QcQj QZ QU QSw Qjk Qcw Qr6 Qc1 QaG QQ QP5 Qac QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiIw {F}(en s:state 64 F)child rec parent prev(kind:word 64)message:= (kind<>n2w 2/\Yl s=Yl(YfL en parent prev) /\ Ya s(strlit "out_start")(Y8(memory en)rec 72) /\ Ya s(strlit "out_size")(Y8(memory en)rec 80)) \/ (kind=n2w 2/\exists sn mid,lreach Qcw.finish_body en YcA sn/\Yl sn=Yl en/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcA,sn)=(None,mid) /\Yj mid rec 8=panSem.Word prev/\ Yl s=Yl(YfL mid parent prev)).
Lemma YiIx(x s:S)parent prev empty:Yl s=Yl(YfL x parent prev) ->FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(YfL x parent prev)).
cbn[YfL set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.
Lemma YiIy(en z:S)child rec parent prev kind message result empty:mapped en ->YE en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjd en rec parent prev kind message -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->exists s last,reached Qcw.finish_body en Yef s/\ YE s parent/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\ Ya s(strlit "child")child/\Ya s(strlit "kind")kind/\Ya s(strlit "msg")message/\ FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\ YiIw en s child rec parent prev kind message/\ evaluate(Yef,s)=(Some result,last) /\Yl last=Yl z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YiIv en z child rec parent prev message result(proj1 M)Flow R A Link Run Keep)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Slot&s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+apply(YiIx mid s parent prev empty Frame).
rewrite(YdyR sn mid None(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path)))Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 en z child rec parent prev kind message result OK R A Link NC Run)as(s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_&_&_&_&Off&Size&_).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj(YiIx en s parent prev empty Frame Empty)(conj(or_introl(conj NC(conj Frame(conj Off Size))))(conj Call End))))))))).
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
Import Qlt Qb3 Qbgb QH4 QZ QGI QP5 Qwk Qab QcQA QaS QlS QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiIz(en x v:T)child parent prev rest bs tx msg fence first:Yl x=Yl(YfL en parent prev) ->YiHc x v child parent prev rest bs tx msg fence first ->YiHc en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,YaK low(globals en) ->YaK low(globals x)).
{ intros low(h&Ptr&Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(YfL en parent prev)).
cbn[YfL set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,Yfk x t bs tx msg fence first ->Yfk en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(Ya3 _ _ bs tx msg fence first Frame).
exact(proj1(YgjM en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,YeP en p b len ->YeP x p b len).
{ unfold YeP,Yj;now rewrite Mem. }
assert(Span:forall u,YUk x x u parent rest ->YUk en en u parent rest).
{ intros u(D&Grow&Words&Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite<-Mem;apply Words.
unfold Yep,YyM,YSc,Yj;now rewrite Mem.
- intros p r I b len L q Q;rewrite<-Mem;exact(Park p r I b len(Rel p b len L)q Q). }
destruct Paths as[(H&R)|(u&z&pl&rows&n&bo&arr&log&builder&M&C&Idx&Run&H& (D&G&W&P) &R&Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _(conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len(Rel p b len L))))).
Qed.
End QcQl.
Module QcQm.
Import QcQf QcQg QcQJ Qa3 Qbzu Qbzv.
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
Import QiV Qb1 QZ QU QXn Qao QfI QaG QQ QP5 Qzs Quz Qab QcQH QcQe QcQB QcQi QcQI QcQA QcQk QcQl QB8 QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiJ0 {F}(en x:state 64 F) (kind:word 64) (p:prog 64)child parent prev(rest:list(word 64*word 64))bs tx msg fence first:=kind=n2w 2 ->exists mid,Yl x=Yl(YfL mid parent prev) /\ Yj mid msg 32=Yj en msg 32/\ deposit_effect en mid child parent prev rest bs tx msg fence first/\ ((p=Yke/\YqJ mid child/\Ybi mid child msg) \/ ((p=YlQ \/p=YAi) /\YiIp x bs tx msg fence first)).
Lemma YiJ1(en s x v:S)child rec parent prev rest bs tx msg fence first kind message empty p o:mapped x ->YH child ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->YiIw en s child rec parent prev kind message ->Yl x=Yl s ->Ya x(strlit "child")child ->YiIl en parent ->YiIk en child parent -> (p=Yke \/p=YlQ \/p=YAi) ->evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YiV en parent ->YGM en parent prev ->YcC en parent prev ->Y8h en parent prev rest bs tx msg fence first ->YiI8 en bs tx msg fence first ->Ybi en child msg -> (forall u:S,Yl u=Yl(YfL en parent prev) ->YiIp u bs tx msg fence first) ->YiJ0 en x kind p child parent prev rest bs tx msg fence first ->Yj v msg 32=Yj en msg 32/\YiHc en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,Yl x=Yl(YfL mid parent prev) /\ Yj mid msg 32=Yj en msg 32/\ deposit_effect en mid child parent prev rest bs tx msg fence first/\ ((p=Yke/\YqJ mid child/\Ybi mid child msg) \/ ((p=YlQ \/p=YAi) /\YiIp x bs tx msg fence first))).
{ destruct Switch as[(_&A&_)|(K&_)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x(eq_trans Eq A)))]. }
destruct Middle as(mid&Sw&Target&Effect&Arms).
destruct(YiIo en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw Out Fit0 Log0 Resources Roots)as(Fit&Log&Full&Pl&Zero& (Chain&Space) &Owned).
assert(Ready:Y1V x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YE in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YE;now rewrite G. }
assert(Body:Yj v msg 32=Yj x msg 32/\YiHc x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad&R&L)|(Good&Success)].
- pose proof(Yoq mid x child msg(f_equal memory Sw)L)as Links.
pose proof(Yfrr mid x child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_& (hp&_&_&_&Ptr&_&Hi&_) &_).
subst p;exact(YiI7 x v child parent prev rest o hp bs tx msg fence first M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl&rows&n&bo&arr&log&builder&H).
exact(YiIt x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first M Fr Gap Ch(conj(proj1 Ready)H)Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final&Body).
split;[rewrite Final,<-Target;unfold Yj;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(YiHh en mid v child parent prev rest bs tx msg fence first(proj1(proj2 Effect)) (YiIz mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End QcQm.
Module QcQn.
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
Import Qa2 Qye Qaa Qao Qcd Qbz QaG QQ QJ QcQD Qps QN QSd Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ys8)Yy1=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)Yy1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiJ2(s t:S)ev rec r:mapped s ->YH ev ->YE s ev ->evaluate(Yjx,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
refine(YiHr s t ev rec Dom Be _ _).
- intros k I;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_registered _ I)s t _(proj1 M)Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.
Lemma YiJ3(s t:S)ev rec:mapped s ->w2n rec+104<=w2n ev ->YxJ s scratchStart(w2n rec) ->evaluate(Ys8,s)=(None,t) ->YH ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(YiHr s t ev rec Dom Be _ _).
- intros k I;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)s t _(proj1 M)Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(Yddk s t scratchStart(w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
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
Import Qbx9 QZ QA9 Qag QU QXn Qcl Qcw Qr6 Qye Ql8 Qao QaG QKU QQ Qzs Quz QJ Qab QcQC QcQn QcQD QN QBl QSd QcE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiJ4(en s last:S)result parent prev kind child empty:mapped s ->YE s parent ->Ya s(strlit "kind")kind ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcw.finish_body en Yef s ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,s)=(Some result,last) -> (kind<>n2w 2 ->forall p v,(p=Yke \/p=YlQ) ->evaluate(p,s)=(None,v) ->YxJ v scratchStart(w2n prev)) ->exists p x v o,Yl x=Yl s/\Ya x(strlit "child")child/\ ((kind=n2w 2/\((Yj s child 160<>panSem.Word(n2w 0) /\p=Yke) \/ (Yj s child 160=panSem.Word(n2w 0) /\p=YAi))) \/ (kind<>n2w 2/\x=s/\(p=Yke \/p=YlQ))) /\ reached Qcw.finish_body en p x/\evaluate(p,x)=(o,v) /\ (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(Yjz,s)=(r,t) /\ ((r=None/\evaluate(Yjx,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yjz Yjx,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yjz,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yni Yjx ltac:(unfold Ym5;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> &Release&_)|(_& -> &_)].
- assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YiJ2 t last parent prev _(YI _ _ _ _ Prefix M)Fr Ev Release).
- exact(YiHp last last parent prev Fr Low Gap(YiHm last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YhFy Qcw.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(YiHq v t last parent prev(YiHp v t parent prev Fr Low Gap(YiHm v t parent prev Frame))Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yjz in Run;apply(Yawy _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Yke \/p=YlQ) /\reached Qcw.finish_body en p s/\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yke;split;[now left|];split;assumption.
- exists YlQ;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Site&Arm).
exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Site&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yni Ys8 ltac:(unfold Ym5;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj(or_introl eq_refl)_)))))).
exact(YiHq u t last parent prev(YiJ3 u t parent prev(YI _ _ _ _ Pick M)Gap(Range p u Which Arm)Run Fr)Tail).
Qed.
End QcQo.
Module QcQp.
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
Import Qt4 QcM QZ Qag QU Qcl Qaa Qao QbR QaG QrP QaP QQ QP5 Qzs Quz Qab Qbv Q4P QN QSd Qa3 QdY QJ7 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example arms_keep_ev:keeps_key(strlit "ev")Ynd Yke=true/\keeps_key(strlit "ev")Ynd YlQ=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YiJ5 {F}(en:state 64 F)parent prev rec:=buffer_below_rec en parent prev/\ (Y8(memory en)rec 80=n2w 0 \/w2n(Y8(memory en)rec 72)+w2n(Y8(memory en)rec 80)<=w2n(Y8(memory en)parent 32)).
Lemma YiJ6 {F}(start x en:state 64 F)child rec parent prev rest:YbX start x ->YaI x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->YH parent ->YkO x en ->YiJ5 en parent prev rec.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&_&_&upper&Ptr&Buffers) (A&B&Ch) (_&_&Window)Low Fr(High&_).
pose proof(proj1 Ex)as(E&R&_).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(Yfyh _ _ _ _ _ _ _ Buffers)as(Lo&Size&Fit&Top&_).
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
unfold YiJ5,buffer_below_rec;rewrite !Keep by(auto||lia);split;[lia|exact Window].
Qed.
Lemma YiJ7 {F}(en s v:state 64 F)parent prev rec p:mapped s ->YH parent ->YE s parent ->YiJ5 en parent prev rec ->Yl s=Yl(YfL en parent prev) ->Ya s(strlit "out_start")(Y8(memory en)rec 72) ->Ya s(strlit "out_size")(Y8(memory en)rec 80) -> (p=Yke \/p=YlQ) ->evaluate(p,s)=(None,v) -> (forall i,Ynv i ->Yj v parent i=Yj s parent i) ->YxJ v scratchStart(w2n prev).
Proof.
intros M Fr Act(Below&Window)Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Eq).
assert(Fields:forall i,Ynv i ->Yj v parent i=Yj en parent i)by(intros i I;rewrite(Bv i I);unfold Yj;now rewrite Mem).
pose proof(YI _ _ _ _ Arm M)as Mv.
assert(Ev:YE v parent).
{ unfold YE in*;rewrite<-Act.
destruct Which as[->| ->];[exact(Yap _ _(proj1 active_writer_table)(Yke,s)(proj1 M)(proj1 arms_keep_ev)None v Arm) |exact(Yap _ _(proj1 active_writer_table)(YlQ,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(Ymr key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(YfRn v parent prev(Y8(memory en)rec 80) (Y8(memory en)rec 72)Mv Fr Ev(YfRl en v parent prev Fields Below)).
+unfold Ya;rewrite Words by auto;exact Size.
+unfold Ya;rewrite Words by auto;exact Off.
+destruct Window as[Z|Fit];[now left|right;right].
unfold Y8;unfold Yj in Fields;rewrite Fields by(unfold Ynv;auto);exact Fit.
Qed.
End QcQp.
Module QcQq.
Import SiteTracker.
Import QcQY QcQb QlS Qar Qlt Qcu QcQf QiV Qjk QcQg Qb1 QP5 QcQJ QB8 Qbzu QfI QcQm.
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
Import Qve QZ QU QXn Qcw Qr6 Qc1 Qao QbR QQ Qzs Quz Qac QJ Qab QcQC QcQo QcQe QcQp QcQA QcQk QcQD QN QSd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJ8 {F}(en z:state 64 F)child rec parent prev rest bs tx msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->YaI en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjd en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcA,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->Yj mid msg 32=Yj en msg 32/\ (YiIb en mid child/\ Yfk en mid bs tx msg fence first/\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP en p b len ->forall a,YA b len a ->memory mid a=memory en a)) /\ (Yj mid child 160<>panSem.Word(n2w 0) ->Ybi mid child msg) /\ (Yj mid child 160=panSem.Word(n2w 0) ->Yaw mid).
Lemma YiJ9(en z:S)child rec parent prev rest bs tx msg fence first result empty:mapped en ->YaI en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->YH child ->w2n child+280<=w2n parent ->YiIl en parent ->YiIk en child parent ->YiV en parent ->YGM en parent prev ->YcC en parent prev ->Y8h en parent prev rest bs tx msg fence first ->YiI8 en bs tx msg fence first ->Ybi en child msg -> (forall u:S,Yl u=Yl(YfL en parent prev) ->YiIp u bs tx msg fence first) -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcC en p r) -> (forall mid:S,Yfk en mid bs tx msg fence first ->Yaw mid ->forall u:S,Yl u=Yl(YfL mid parent prev) ->YiIp u bs tx msg fence first) -> (forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child) ->YiJ5 en parent prev rec ->YiJ8 en z child rec parent prev rest bs tx msg fence first ->exists v,(Yj v msg 32=Yj en msg 32/\YiHc en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
pose proof Chain as(A&R&Sp).
assert(Link:exists kind message,Yjd en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct(YiIy en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)as(s&last&At&Ev&Cur&Ch&K&Msg&E&Switch&Call&End).
assert(Window:kind<>n2w 2 ->forall p v,(p=Yke \/p=YlQ) ->evaluate(p,s)=(None,v) ->YxJ v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_&Eq&Off&Size)|(Bad&_)];[|contradiction].
exact(YiJ7 en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size Which Done(YiIn en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YiJ4 en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)Ev K Ch E At Fr Low Gap Flow Call Window)as(p&x&v&o&Eq&C&CaseP&Path&Body&Out&Tail).
assert(Which:p=Yke \/p=YlQ \/p=YAi)by tauto.
exists v;split.
{ exact(YiJ1 en s x v child rec parent prev rest bs tx msg fence first kind message empty p o(path_mapped _ _ _ _ M Path)Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0 ltac:(intro Two;subst kind;destruct Switch as[(Ne&_)|(_&sn&mid&Path0&F&K0&Ch0&Msg0&Pre&Saved&Sw)]; [exact(False_rect _(Ne eq_refl))|];destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)as(Target& (High&Pass&Park) &Fail&Success);destruct(YiIh en sn mid M F Pre)as(Dom&Grow);pose proof(conj High(YiId en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];assert(E160:Yj s child 160=Yj mid child 160)by(unfold Yj;now rewrite(f_equal memory Sw:memory s=memory mid));destruct CaseP as[(_& [(NZ&Bad)|(Zero&Good)])|(Ne&_)]; [left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite<-E160]] |right;split;[now right|apply(Lookup mid Pass);[apply Success;now rewrite<-E160|exact(eq_trans Eq Sw)]] |exact(False_rect _(Ne eq_refl))])). }
exact(YiHq v last z parent prev Tail(YiHp last z parent prev Fr Low Gap(YiHm last z parent prev(eq_sym End)))).
Qed.
End QcQq.
Module QcQr.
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
Import Qbgh Q5H Q7c Qb1 QZ Qaa Qao QEP QnA QaQ QN Qar Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJA(s t:T)child bs tx msg fence first owns:YH child ->YOA s t child ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns/\ (forall b len,owns b len ->forall a,YA b len a ->memory t a=memory s a) /\ (Yaw s ->Yaw t) /\ (Ybi s child msg ->Ybi t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G&D&B&Outside).
pose proof(Ygjr _ _ _ Fc Change)as W.
pose proof R as(h&_&_&_&H&Al&Max&_&_&_&Msg&Top&_&_&_&_&_&_&_&Fit).
split;[exact(Yjg s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G)W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a(_&End);destruct(Fit _ _ O)as(_&_&Bound);apply W;lia.
- split.
+refine(Yut s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+assert(Safe:Ygjx s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(Ygk7 s t child child Safe Fc(or_introl eq_refl)msg _).
intros i I;unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcQr.
Module QcQs.
Import Qb9B Qb1 Qam QZ QcKG QaG.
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
Import QfR Qb4m Qb99 Qb3 Qt4 Qat QdQ QU Qdw QUM Qaz8 QAx Qao QbR Qm4 QQ QCZ Qab Qb9A QlL QcQB QcQA QlS QjZ QN Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJB(e last:T):witer journal_guard journal_body e last ->last=e \/exists snap count,Ya e(strlit "snap")snap/\ FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(YapM e v Guard Nonzero)|exact Done].
Qed.
Theorem YiJC(start x mid ep en:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YaI x child rec((parent,prev)::rest) ->Yvh start x ->YsS x bs tx msg fence first ->YH parent ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)rest ->YH p) ->Yaw x ->YbV bs tx log bo arr floor ->Yl mid=Yl x ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->Yl en=Yl ep -> (forall snap count,Yj x child 160<>panSem.Word(n2w 0) ->Yj x rec 24=panSem.Word snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP x p b len ->YGt x tx log b len)) ->Yj en msg 32=Yj x msg 32/\Yaw en/\ Ycc x en bs tx msg fence first/\ (YH child ->Ybi x child msg ->Ybi en child msg) /\ YkO x en/\ pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:Yl en=Yl x ->Yj en msg 32=Yj x msg 32/\Yaw en/\ Ycc x en bs tx msg fence first/\ (YH child ->Ybi x child msg ->Ybi en child msg) /\ YkO x en/\ pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold Yj;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(Ycb x en Eq Links)|].
split;[exact(Ya3 x en _ _ _ _ _ Eq)|].
split;[intros _;exact(Yoq x en child msg(f_equal memory Eq))|].
split;[exact(Ynk x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiHi x en parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older(Ynk x en Eq)(Ya3 x en _ _ _ _ _ Eq)_).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(classical_dec(Yj x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:YE mid child)by(unfold YE;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:Yj mid child 160=panSem.Word(n2w 0))by(unfold Yj;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(Yhzz mid ep child(proj1 Mm)Act Flag Call);exact Mid. }
destruct(YeXo mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:Yl e=Yl x)by(now rewrite Fe,Mid).
assert(Ye:Yl en=Yl last)by(now rewrite End,Fl).
destruct(YiJB e last W)as[Eq|(snap&count&S&N&Lt)].
+apply Frame;now rewrite Ye,Eq,Xe.
+unfold Ya in Snap,S;rewrite Snap in S;injection S as<-.
change(eval mid YeXd=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(Ym0 _ _ _ _(YdJ mid _ rec 24 Cur)Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
destruct(YME e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycb x e Xe Links)Bounds(YeXi x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)W)as(_&LastLinks&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj en msg 32=Yj last msg 32).
exact(Yf1k e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(YeXi x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)Groups 32 ltac:(lia)). }
split;[exact(Ycb last en Ye LastLinks)|].
split;[exact(Yfa x e en _ _ _ _ _(Ya3 x e _ _ _ _ _ Xe) (Yfa e last en _ _ _ _ _ Move(Ya3 last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(Yoq last en child msg(f_equal memory Ye)).
exact(Yf1l e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child(YeXi x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)High Groups Fc(Yoq x e child msg(f_equal memory Xe)L)). }
split;[exact(Yps x e en(Ynk x e Xe)(Yps e last en High(Ynk last en Ye)))|].
refine(YiHj start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older(Yps x e en(Ynk x e Xe)(Yps e last en High(Ynk last en Ye))) (Yfa x e en _ _ _ _ _(Ya3 x e _ _ _ _ _ Xe) (Yfa e last en _ _ _ _ _ Move(Ya3 last en _ _ _ _ _ Ye)))_ _).
*apply(YerH x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,Yn e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold Yn in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound(Qb4m.YerE x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
*intros p r Old b len Part.
destruct Live as(rn&prior&L&R).
destruct Own as(owns&Rt&Seg).
exact(Yf1f x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False) (ex_intro _ rn(ex_intro _ L R))Rt(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)) (Sep p r Old b len Part) (fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End QcQs.
Module QcQt.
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
Import QfR QbXK Qb4m Qb99 Qb3 Qt4 Qbzk Qat Qb1 QZ QU Qdw Qjk QAx Qy9 Qao Qm4 QQ Qab Qb9A QcQs Qb9B QeK QlS QjZ QN Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QaQ Qar.
Lemma YiJD(origin x e last y:T)bs pl rows n bo arr tx log buf address msg fence first(frames:list(word 64*word 64)):Yl e=Yl x ->Yl y=Yl last ->YsM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first -> (exists owns,YZ x bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeP origin p b len ->owns b len) ->YJK e last log -> (forall p r,List.In(p,r)frames ->forall b len,YeP origin p b len ->YGt x tx log b len) ->forall p r,List.In(p,r)frames ->forall b len,YeP origin p b len ->forall q,YA b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live(owns&R&Seg)Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(Yeqz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof(Yf1f x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)L R O(Sep p r I b len Part) (fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len O)as(Base&Size&Roof).
assert(Bound:forall hp,Yn e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yn in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as<-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound(Qb4m.YerE x e _ _ _ _ Xe G))q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.
Lemma YiJE(origin x y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yaw x ->YbV bs tx log bo arr floor ->Ybi x child msg -> (exists owns,YZ x bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeP origin p b len ->owns b len) -> (exists e last,Yl e=Yl x/\witer journal_guard journal_body e last/\Yl y=Yl last) -> (forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->Yl y=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeP origin p b len ->YGt x tx log b len) ->Yj y msg 32=Yj x msg 32/\YkO x y/\Ycc x y bs tx msg fence first/\ Ybi y child msg/\(forall p r,List.In(p,r)frames ->forall b len,YeP origin p b len ->forall q,YA b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res(e&last&Xe&W&Ye)Seed.
destruct(YiJB e last W)as[Same|(snap&count&S&N&Lt)].
- assert(F:Yl y=Yl x)by(now rewrite Ye,Same,Xe).
split;[unfold Yj;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(Ynk x y F)(conj(Ya3 x y _ _ _ _ _ F) (conj(Yoq x y child msg(f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(YeXi x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YME e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycb x e Xe Links)Bounds Le W)as(_&_&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj y msg 32=Yj last msg 32).
exact(Yf1k e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(Yps x e y(Ynk x e Xe)(Yps e last y High(Ynk last y Ye)))|].
split;[exact(Yfa x e y _ _ _ _ _(Ya3 x e _ _ _ _ _ Xe) (Yfa e last y _ _ _ _ _ Move(Ya3 last y _ _ _ _ _ Ye)))|].
split.
+apply(Yoq last y child msg(f_equal memory Ye)).
exact(Yf1l e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child Le High Groups Fc(Yoq x e child msg(f_equal memory Xe)Ch)).
+exact(YiJD origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.
Lemma YiJF(x sn y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yaw x ->YbV bs tx log bo arr floor ->Ybi x child msg ->Ycx x bs tx msg fence first frames ->Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yj x child 160<>panSem.Word(n2w 0) ->evaluate(YcA,sn)=(None,y) -> (forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->Yl y=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeP x p b len ->YGt x tx log b len) ->Yj y msg 32=Yj x msg 32/\YkO x y/\Ycc x y bs tx msg fence first/\ Ybi y child msg/\(forall p r,List.In(p,r)frames ->YhK8 x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgMY sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns&R&Seg).
exact(YiJE x x y child bs pl rows n bo arr tx log buf msg fence first floor frames M Fc Links Bounds Ch(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye))))Seed).
Qed.
End QcQt.
Module QcQu.
Import Qad Qaa Qbgh.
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
Import Qbgh Q3W Qb99 Q5H Q7c Qb3 Qbzk Qat Qb1 QZ QT QU QPZ Qdw Q71 QDL QW7 QAx Qao QaG QrP Qm4 QQ Qab QcQY QcQr QcQt QeK QlS QjZ QN Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiJG(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:mapped s ->YH child ->YE s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yaw s ->YbV bs tx log bo arr floor ->Ybi s child msg ->Ycx s bs tx msg fence first frames ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl t=Yl last -> (forall u,evaluate(Y1b,h)=(None,u) ->evaluate(Ygjp,u)=(None,last) ->forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->Yl u=Yl w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeP s p b len ->YGt h tx log b len) ->Yj t msg 32=Yj s msg 32/\YiIb s t child/\Ycc s t bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->YhK8 s t p) /\ Yj t child 160<>panSem.Word(n2w 0) /\Ybi t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch(owns&R&Seg)Pre Run Caught Err Handler End Seed.
destruct(Ygjs s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJA s h child bs tx msg fence first owns Fr Fee R)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YMR _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YiJE s h u child bs pl rows n bo arr tx log buf msg fence first floor frames Mh Fr(Lh Links)Bounds(Chh Ch) (ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (Ygjt h u Mh Restore)(Seed u Restore Tail))as(Target&High&Move&Child&Park).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YE u child)by(unfold YE;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymr _ Y1b eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygjq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOA u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
destruct(YiJA u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_&Final&_&Ct).
split.
{ pose proof R as(hp&_&_&_&_&_&Lim&_&_&_&Room&Top&_).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by(rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Lim;lia).
unfold Yj in Target|-*;now rewrite(Ygjr _ _ _ Fr Change _ Below),Target,(Ygjr _ _ _ Fr Fee _ Below). }
split.
- destruct(Ygjz s h u t child Fee High Change)as(H&K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply YMJ;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+intros O Q;exact(proj1(YiJA u t child bs tx msg fence first O Fr Change(Move O(proj1(YiJA s h child bs tx msg fence first O Fr Fee Q))))).
+split.
*intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
*split;[|exact(Ct Child)].
unfold Yj;rewrite(f_equal memory End:memory t=memory last);unfold Yj in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End QcQu.
Module QcQv.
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
Import Qbgh Qb99 QZ Qdw QAx Qaa Qao Qoq QnA QN Qau Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJH(x y:T)child bs pl rows n bo arr tx log address builder msg fence first floor:YH child ->YOA x y child ->YbV bs tx log bo arr floor ->YsM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YsM y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first/\ forall b len,YGt x tx log b len ->YGt y tx log b len.
Proof.
intros Fr C(Before&After&Bo&Arr&_)Live.
pose proof C as(G&D&B&_).
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(Ygjr _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YeXl x y h h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Live _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)Before ltac:(lia)).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yn in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeXj x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Seg(Lo&Hi);symmetry;apply Keep;pose proof(YRL y h r c k Ready Seg);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yj in S|-*;rewrite Keep;[exact S|].
rewrite Yo by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QcQv.
Module QcQw.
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
Import Qlt Qb99 Qat Qb1 QZ QU Qdw Qjk Qcw QAx Qc1 Qao QbR Qm4 QQ Qto Qab QcQq QcQY QcQt QeK QlS QjZ QN Qar SiteTracker Qcu Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJI {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->YaI en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjd en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcA,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev -> (Yj en child 160=panSem.Word(n2w 0) ->Yj mid msg 32=Yj en msg 32/\ (YiIb en mid child/\ Yfk en mid bs tx msg fence first/\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP en p b len ->forall a,YA b len a ->memory mid a=memory en a)) /\ (Yj mid child 160<>panSem.Word(n2w 0) ->Ybi mid child msg) /\ (Yj mid child 160=panSem.Word(n2w 0) ->Yaw mid)) /\ (Yj en child 160<>panSem.Word(n2w 0) -> (forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->Yl mid=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP en p b len ->YGt en tx log b len)).
Lemma YiJJ(en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped en ->YH child ->Yaw en ->YbV bs tx log bo arr floor ->Ybi en child msg ->Ycx en bs tx msg fence first((parent,prev)::rest) ->YiJI en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJ8 en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(YiJF en sn mid child bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc Links Bounds Ch Res Eq K C NZ Pre(Fail NZ))as(Target& (High&Keys&_) &Move&Child&Park).
split;[exact Target|].
split.
- split.
+split.
*intros a A;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia.
*intros k I;apply Keys;cbn in I|-*;tauto.
+split;[intros O R;exists O;split;[exact(Move O R)|intros;assumption]|exact Park].
- split;[intros _;exact Child|].
intro Z;exfalso;apply NZ;rewrite<-Z;unfold Yj;symmetry;apply High.
change(w2n Yy)with scratchStart;rewrite frame_offset by(first[exact Fc|lia]);pose proof(proj1 Fc);lia.
Qed.
End QcQw.
Module QcQx.
Import QjP Qup Qum Qay.
Import SourceSemantics Parameters.
Import QcQa QG Qan QaL.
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
Import Qbgh Qbgi Qbgj Q3W Qb99 Qat Qb1 QZ QT QU QPZ Qdw QDL Qjk Qcw QAx Qc1 Qao QbR Qm4 QQ QJ Qab QcQq QcQu QcQZ QcQv QcQw QeK QlS QjZ QN SiteTracker Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJK {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->YaI en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yjd en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcA,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev -> (Yj en child 160=panSem.Word(n2w 0) -> (forall d done err h last,reached Qcw.finish_body en(Yh guestFn_create_finish)d ->Ya d(strlit "child")child ->Ya d(strlit "msg")message ->Yl d=Yl en ->evaluate(Yh guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->reached Qcw.finish_body en Yf1B h ->Yl h=Yl done ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl mid=Yl last ->forall u,evaluate(Y1b,h)=(None,u) ->evaluate(Ygjp,u)=(None,last) ->forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->Yl u=Yl w ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP en p b len ->YGt en tx log b len)) /\ (Yj en child 160<>panSem.Word(n2w 0) -> (forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->Yl mid=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP en p b len ->YGt en tx log b len)).
Lemma YiJL(start en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcw.finish_body en -> (exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yam en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YiIV start(clock z) ->YiIR start ->w2n(YD bs)+59<=w2n tx ->YbC en log ->mapped en ->YH child ->Yaw en ->YbV bs tx log bo arr floor ->Ybi en child msg ->Ycx en bs tx msg fence first((parent,prev)::rest) ->Yi0A bs tx msg fence first en child rec ->YiJK en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJ8 en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(YiJJ en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(Ygk1 Qcw.finish_body en sn mid child message(Yaa _ _ _ _ Path) (proj1 M)K C Msg Z Pre)as(d&done&At&Kid&Name&Frame&Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv&Body&End)|(err&h&last&Body&Hit&Err&Caught&Handler&End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(YiIf en mid child message bs tx msg fence first((parent,prev)::rest)M(proj1 Chain)Fc Res Links Ret(YiIg start en mid z _ child message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Ms Base Low HitEn Run Get Clear Gap Names(ex_intro _ floor Bounds)Fc Cursor Rt Res(Keys(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))))as(Target&H&Pass&Park&Flag&L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _(NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(Ygjs en d done h child err M(proj1 Chain)F Body Caught)as(_&Fee).
assert(Keep:forall u,evaluate(Y1b,h)=(None,u) ->evaluate(Ygjp,u)=(None,last) ->forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->Yl u=Yl w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,YsM h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeP en p b len ->YGt h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address&Live) &Sep).
destruct(YiJH en h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fc Fee Bounds Live)as(L&Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(YiJG en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc(proj1 Chain)Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)as(Target&H&Pass&Park&NZ&Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _(NZ E))).
Qed.
End QcQx.
Module QcQy.
Import Qwx QcP8 Qjx QcM.
Import SiteTracker Qjk QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QcM QZ QdQ Qgi Qcw Qgc QcX Qcn FrameIterationWork Qa5 Qao QaG QaP Qcs QaU QaX Qbr QaR QaI Qb8 Qai QJ Qab QcQe QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiJM {F}(start x y:state 64 F):=forall child rec parent prev,YE x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached YR(dec_clock x)Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->clock y<=clock z ->YE en child ->reached QG.entry_call start Qcw.finish_body en/\YiIk en child parent/\ forall sn post,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,post) ->YqJ post child.
Lemma YiJN input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->YbX start x ->YbE(dec_clock x)y j ->YiJM start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Hit.
assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(Y0x input ctxt s0 k(cut+1)head x ep en D Layout Late H Pre On Iter Route Edge)as(_&Keys).
destruct Bx as(kid&rec&tail&root&stack&Ex&Rest).
destruct Ex as(_&_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as<-.
unfold YE in Act1,Act;rewrite Act in Act1;injection Act1 as<-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(YiEZ input ctxt s0 k(cut+1)en z result c D r Layout CurEn Rlo ltac:(lia)U P Hit Body(N.le_trans _ _ _ Low Time)Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(YiER input ctxt s0 k(cut+1)en c D Layout ltac:(lia)Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow(N.le_trans _ _ _ Low Time))). }
Qed.
End QcQy.
Module Q7N.
Import Qjx QcQy Qup Qum.
Import SiteTracker Qjk QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QcM QZ QdQ Qgi Qcw Qgc QcX Qcn FrameIterationWork Qa5 Qao QfI QbR QaG QaP QaU QaX Qbr QaR QaI QCZ Qai Qcp QJ Qab Qov QlL QcQe QcQ8 QcQA QJx QN QG QJ7 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiJO {F}(start x y:state 64 F)bs tx msg fence first:=forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya6 y parent prev ->Yd9 x y parent prev ->YcC x parent prev ->Yj y msg 32=Yj x msg 32/\YiHc x y child parent prev rest bs tx msg fence first.
Definition YiJP {F}(x:state 64 F):=forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).
Definition YiJQ {F}(start x y:state 64 F):=forall child rec parent prev,YE x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached YR(dec_clock x)Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->clock y<=clock z ->YE en child ->reached QG.entry_call start Qcw.finish_body en/\YiIk en child parent/\ forall sn post,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,post) ->YqJ post child.
Definition YiJR(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->YbE(dec_clock x)y j ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x -> (YiIV start(clock y) ->YiIR start ->YiJP x ->YiJQ start x y ->YiJO start x y bs tx msg fence first) ->Yj y msg 32=Yj x msg 32/\Yvh start y/\Ys2 y msg/\YsS y bs tx msg fence first/\YuH y.
Lemma YiJS input ctxt s0 k cut head bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head -> (forall x,Qbr.driver_prefix head x ->cut+1<=clock x ->Y7 x) ->YiJR start head(cut+1)bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(YiHa input ctxt s0 k cut head bs tx msg fence first x y j D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJN input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YiIW input ctxt s0 k(cut+1) (clock y)D U P Low) (YiIS input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target&Paths).
split;[exact Target|]. destruct Paths as[(Span&Pass)| (u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiHe x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiHf x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
Qed.
End Q7N.
Module QcQz.
Import QcQD.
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
Import Qb3 Qbzz QUt Qao QfI QbR QUA QlL QcQA QlS QN Qar QbAE Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJT(x u z y:T)parent prev rest hp:YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcC u parent prev ->Yn u hp ->w2n hp<=scratchStart -> (forall p r,List.In(p,r)rest ->forall b len,YeP x p b len ->w2n b+len<=scratchStart) ->YUk x u z parent rest ->pop_tail z y parent prev ->YUk x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit(D&G&W&Park)(E&Grow&Heap&_).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _(W q Q)).
destruct(Yzx u parent prev hp q(Yfg u parent prev Full)Fr Ptr Q)as[H|H].
+apply Heap;left;lia.
+apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _(Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold YA in Cell;lia.
Qed.
Theorem YiJU(x z y:T)child rec parent prev rest bs tx msg fence first:YaI x child rec((parent,prev)::rest) ->YsS x bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcC x parent prev ->pop_tail z y parent prev ->YiHc x z child parent prev rest bs tx msg fence first ->YiHc x y child parent prev rest bs tx msg fence first.
Proof.
intros C(owns&R&Seg)Fr Gap Low Room Before Effect Paths.
destruct R as(hp&_&_&_&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,YeP x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len(Seg child rec _ C p r(or_intror(or_intror Old))b len(or_introl Part)))as(_&_&Roof);lia. }
pose proof Effect as(_&_&_&Pass).
destruct Paths as[(Span&Move)|(u&v&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&First&Last&Move&End)].
- left;split;[exact(YiJT x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more&Ru&Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru)Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move(Yfa v z y _ _ _ _ _ End(Pass bs tx msg fence first))))))))).
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Lim&_).
destruct(Yf66 u v h M H Al Lim Call)as(k&P&_&_&Hi).
destruct First as(D&G&W&_).
pose proof(Yoi x u parent prev Before D G W)as Full.
pose proof(YhKd u v parent prev h child M Fr Gap(proj1(proj1 I))Ch H Lim Al Full Call)as Returned.
exact(YiJT x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End QcQz.
Module QcR0.
Import Q5T QUM QjP QgW Qaa Qup Qum Qan QcQx QcQY QeY QcQg Qhr Qay QaC QcQJ QJx Qkx Qu5 QcQB QB8 Qbzu Qbzv Qad Qto Qa3 Qt4.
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
Import Qve QbsI QbxQ QcM Qat QZ QgB QhA Qdw Qgi Qfb Qcw Qh7 Qcn FrameIterationWork Qa5 Qao QfI QbR QaG QaU Qm4 QaX QaR QQ QbF Qb8 Qac QCZ Qcp QJ Qab QlL QcQq QcQC QcQs QcQe QcQp Q7N QcQz QcQD QN Qa3 Qru Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiJV {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya6 y parent prev ->Yd9 x y parent prev ->YcC x parent prev ->forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->YSZ x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first.
Theorem YiJW(start x y:T)j bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YbC x log ->mapped x ->YbX start x ->Yvh start x ->YsS x bs tx msg fence first ->Ys2 x msg ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->w2n(YD bs)+59<=w2n tx ->Yaw x ->YbV bs tx log bo arr floor ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j ->You bs tx msg fence first x ->YiJV x y bs pl rows n bo arr tx log buf msg fence first ->YiIV start(clock y) ->YiIR start ->YiJP x ->YiJQ start x y ->YiJO start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:Ymw y)by(destruct(Ye8 y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg7d(dec_clock x)y j(proj1 M)Run Act Step)as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcw.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\ (Yl y=Yl z \/exists h u,Yl h=Yl z/\evaluate(YxA,h)=(None,u) /\Yl y=Yl u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaM _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymt _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiJC start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YE in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y8h en parent prev rest bs tx msg fence first).
{ refine(YiI9 x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(RootEn:YiI8 en bs tx msg fence first).
{ exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Yoi x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfDl start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(YcNQ x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yy)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:YiV en parent).
{ unfold YiV,Ybk in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YGM en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhKU x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(Yh6L start x en child rec _ Bank Chain(YcS _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Mz:mapped z)by exact(YI _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya6 u parent prev)by(change(Ya6(Yl u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhGU h u parent prev Mh Fr Room Su Catch))). }
assert(Parent:memory x rec=panSem.Word parent/\Yj x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail&E0);injection E0 as<- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent&Previous).
pose proof(proj1(proj1(YaM _ _ _ N)))as Fc.
assert(Finish:Yah(Some result))by(destruct Flow as[(rv& ->)|(exn& ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YiIV start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn&Fields&Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
pose proof(YiIm start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YiJ6 start x en child rec parent prev rest Bank Chain(Saved parent rec B Parent)(YcS _ _ _ Ex)Fr High)as Output.
assert(EntryKey:Yi0A bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(YcS _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaM _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yj en rec i=Yj x rec i).
{ intros i Small;unfold Yj;apply(proj1 High);change(w2n Yy)with scratchStart.
destruct Fc as(_&Roof&_);rewrite Yo by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Ycf x en bs tx msg fence first key Move Held))].
unfold Yj;rewrite(proj1 High);[exact Cell|change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->YSZ en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi1W x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(YeXo mid ep(proj1 Mm)Call)as[Same|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
+rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+destruct(YiJB e last W)as[->|(snap&cnt&_&Name0&Lt)].
*assert(Eq0:Yl en=Yl x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
*rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YiJK en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
destruct(YiJ9 en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn(ChildEn Fc Child0) (fun u=>YiIq en u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RtEn LinksEn Addr) (YiIe x en root stack child rec parent prev rest bs tx msg fence first N ltac:(destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets)High Transfer)ltac:(intros post Pass L u Sw;destruct(Pass(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RtEn)as(more&Ru&Sub);exact(YiIq post u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yet post bs tx msg fence first _ more Ru Sub)L Addr Sw))Restore Output(YiJL start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Ms Base Low HitEn Cursor RtEn GetZ Clear Addr(Ymv YR(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths))as(v& (TargetV&Short) &Tail).
assert(Total:pop_tail v y parent prev).
{ refine(YiHq v z y parent prev Tail _).
refine(YiHp z y parent prev Fr ltac:(lia)Room _).
exact(YiHo z y parent prev Mz Fr ltac:(lia)Room St Exit). }
split.
{ rewrite<-TargetEn,<-TargetV;unfold Yj;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h&_&_&_&_&_&Lim&_&_&_&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
refine(YiJU x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia)Room Before Total(YiHh x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End QcR0.
Module QcR1.
Import Qc12.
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
Import QX2 Qlt Qc1p Qc1q QbWc Qbvr Qb3 QbwJ QcM QZ Qgi Qhv QaF FrameIterationWork QbU QfI QbR QaG QbF2 Qkt QqA QQ QbF QjO Qwk QCZ Qov Q3U QlS QN Qar Qa3 QiA Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiJX {F}(s t:state 64 F)ev rec tail:= (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeP s p b len ->forall x,YA b len x ->memory t x=memory s x) /\ (exists l,YDI t ev rec l/\Yj t ev 88=panSem.Word l).
Lemma YiJY(s:S)frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r]rest IH];[exact(fun _=>Logic.I)|].
intros(_&O&Sep);exact(conj(IH O)Sep).
Qed.
Theorem YiJZ(start x u:S)lower root stack ev rec tail pc bs tx msg fence first:let a:=Ybg(YaX(dec_clock x))pc in let y:=Ykr(dec_clock x)u pc in mapped x ->Y7 x ->evaluate(Yz,a)=(None,u) ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yv6 start x bs tx msg fence first ->Yfk a u bs tx msg fence first -> (qbb a ev rec u \/YWx start a a u ev rec tail lower) ->YbX start y ->YuH y -> (forall p,Yep a ev p ->scratchStart<=w2n p ->memory u p=memory a p) -> (~YE u ev ->~YIx u) ->YiJX x y ev rec tail ->Yvh start y.
Proof.
intros a y M(hp&fp&sp& (Hp&_) &_)Call C N((Bank&X) &Res)Pass Route Next Ord Hot Empty(Heap&Parent).
destruct(X ev rec tail C)as((l&Inv) &Park).
assert(Obs:Yd9 x y ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
pose proof(Yqp x y ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(Move:Yfk x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns(Ya3 x a bs tx msg fence first eq_refl owns R))as(more&T&Sub).
exists more;exact(conj(Ya3 u y bs tx msg fence first eq_refl more T)Sub). }
destruct(YhNo x y root stack ev rec tail l bs tx msg fence first hp(proj1(evaluate_invariants _ _ _ _ Call)) (YhNn a u M Call)N Hp Inv(Res ev rec tail C)Move Heap Park Obs Hot)as((Fp&Tl&Sep) &Away&Held).
pose proof(Yfyi _ _ Next)as B.
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&Capture&child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(lp&Place&Slot).
exact(proj1(YfWX start y ev rec tail lp bs tx msg fence first B(conj Et(conj Ct Sp))Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~YE u ev).
{ unfold YE in Et|-*;intro E;rewrite Et in E;injection E as<-.
destruct(YaM _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Capture Diff fresh Ct)as(_&_&Ready).
destruct(YhMQ y child fresh(YI _ _ _ _ Call M) (YhMR u y child fresh eq_refl(Ready child Et)))as(Full&lc&Place&Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaI y child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(Yf89 y ev rec tail Fp Tl)as All.
refine(proj1(YfWX start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All(YhEQ y child fresh _(YiJY y _(Ord _ _ _ Ct0))Full All)Place Slot(conj Parent(conj Sep Away)))).
destruct Held as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
+injection Pair as<- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+exact(Kept p r I b len Rel).
Qed.
Lemma YiJa(start a u:S)ev rec tail lower:mapped u ->(qbb a ev rec u \/YWx start a a u ev rec tail lower) -> ~YE u ev ->~YIx u.
Proof.
intros M[(((Act&_) &_) &_)|(_&_&Capture&child&fresh&kind&msg&Act&Cur&_)]Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_&_&Ready).
destruct(Ready child Act)as(_&_&Seed).
exact(proj2(Seed u M eq_refl)).
Qed.
End QcR1.
Module QcR2.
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
Import Qbru QbwK QZ QT QU QfX Qfb Qd5 QaF Qaa QbL Qao QfI QbR QaG QfE QQ Qbd Qwk QAk QaA QbAh QJ Qab QcR1 QlL Qa9B QlS QgM QN QJV Qap Qf0 Qae Qad Qa6.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y1r {F}(a z:state 64 F)ev rec tail:=YiJX a z ev rec tail/\ (forall p,Yep a ev p ->scratchStart<=w2n p ->memory z p=memory a p).
Definition Y97 {F} op main(start a:state 64 F)ev rec tail:= (forall h y r,reached main start(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Y1r a y ev rec tail) /\ (forall h y exn,reached main start(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->YE y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word y/\Y1r a y ev rec tail).
Theorem YiJb op main(start a out:S)ev rec tail hp:YuS a ev rec tail ->Yn a hp ->scratchStart<=w2n rec -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeP a p b len ->w2n b+len<=scratchStart) ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Y97 op main start a ev rec tail ->evaluate(Yz,a)=(None,out) ->Y1r a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap(Success&Failed)Call.
set(en:=YaY a(n2w op)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMW op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNN op Valid))as Fn.
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YAG main start en z op _ _ rv(Yh5a op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(Y1r a(Yl z)ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YAF main start en z op _ _ exn(Yh5a op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YE(Yl z)ev/\ FLOOKUP(globals(Yl z))(strlit "cur_cont")=Some(ValWord rec) /\ empty_word(Yl z) /\Y1r a(Yl z)ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez&Cz&Bz& (Heap&l&Pl&Slot) &Keep).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoS entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Y1r a(Yl out)ev rec tail).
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
*change(YhER u ev rec).
assert(Same:forall i,List.In i[8;88;232] ->Yj u ev i=Yj z ev i).
{ intros i I;unfold Yj;apply Words;split.
- intros off Off SameAddr;apply Ydy in SameAddr;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(Yf8V a ev rec hp p(Yfg a ev rec(proj1 Pack))Fe Hp Low Own).
Qed.
Lemma YiJc op main(start a u:S)ev rec tail l bs tx msg fence first:YaI a ev rec tail ->xinv ev rec tail l a ->YsS a bs tx msg fence first ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Y97 op main start a ev rec tail ->evaluate(Yz,a)=(None,u) ->Y1r a u ev rec tail.
Proof.
intros C(Exec&Pack&_) (owns&R&Seg)Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp&_&_&_&H&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
refine(YiJb op main start a u ev rec tail hp Pack H(YcS a ev rec Exec)_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n Yy)with scratchStart in Limit.
exact(N.le_trans _ _ _(proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D)))))Limit).
Qed.
End QcR2.
Module QcR3.
Import QcNz QcNv QB8 QcLY QcNy Qbwa QkW.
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
Import Qb1 QT Q3j QbZ QaF Qao Qcd QfE QbI Qah QcMB QS7 Qqe Qqf QQ QjG Qac Qai Qaq QJ QbD Qab Qaj QcR2 QlC QY QaL QN QG QdY QBB QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YiJd {F} op(a:state 64 F)ev rec tail:=forall h y result,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(result,y) -> ( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->Y1r a y ev rec tail.
Lemma YiJe tail input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 -> ((forall e pre,reached Yz a(Yh(Yax op))e ->Yl e=Yl a ->evaluate(Ydz(Yh(Yax op)),e)=(None,pre) ->YiV pre ev) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->forall site name args,Ydx Yic name=true ->name<>strlit "extend_memory" ->YN site name args ->YcQ(Ydz(Yh(Yax op)))h(rjbL h ev rec)site name args) ->YiJd op a ev rec tail) ->Y97 op Yz a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6I input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9I input ctxt s0 k lower a u e e ev rec YgO(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6J a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiBc input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiBe _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6J a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:YiJd op a ev rec tail).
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
{ assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Feq);split;[exact(conj(Yey a e ev rec MG Ex)(fun q _=>eq_refl))|];split;[exact(Yed a e ev MG Pb)|];unfold Y7,YaH in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(YiBX e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter InnerBody Fl.
destruct(YgZ YgO _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YGx start x z e site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(YhEy start x z site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
assert(MG:Yx h=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 h).
{ unfold Y7,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(Yfwr start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(WWcb h _ Kind At Root Eq)(Yey a h ev rec MG Ex) (Yed a h ev MG Pb)Ah Run)as((((V&C&E&_) &_) &_) &_).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcR3.
Module Q8r.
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
Import QC9 QbwW QbYn QT Qd3 Qd5 QaF Qao QfE QfJ Qbm QbO QbF Qbd Qai QJ Qab QcR3 QlC QB8 QlS QY QN Qar QG Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YPD {F}(s pre:state 64 F)ev:=forall rec a,YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->Ye3 ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).
  Lemma YiJf(s pre:S)ev:YPD s pre ev ->YD2 s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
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
Definition YiJg {F} op(a:state 64 F)ev(rec:word 64)tail:=let body:=Yh(Yax op)in(forall h,reached Yz a body h ->Yl h=Yl a ->forall pre rr,evaluate(Ydz body,h)=(rr,pre) ->YaZ rr ->YPD a pre ev) /\ (forall h y r,reached Yz a body h ->Yl h=Yl a ->evaluate(body,h)=(r,y) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,YeP a p b len ->forall x,YA b len x ->memory y x=memory a x).
Lemma YiJh input ctxt s0 k lower(a u:S)op ev rec root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a -> (forall e pre,reached Yz a(Yh(Yax op))e ->Yl e=Yl a ->evaluate(Ydz(Yh(Yax op)),e)=(None,pre) ->YiV pre ev) ->YiJg op a ev rec tail ->YiJd op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room(Prefix&Heap)h y r At Eq Eval Flow.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(YhEq input ctxt s0 k lower a h y(Yax op)r ev rec root stack tail l hp ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le)Kind Nest X Hp Hi(fun pre rr E L=>YiJf a pre ev(Prefix h At Eq pre rr E L)) (fun pre E=>Room h pre At Eq E)Eval Flow)as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End Q8r.
Module QcR4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbwU QKa QbYk QbwV Qd5 QbF Qbd QcR2 Q8r QeK QN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiJi(s t:S)ev rec root stack tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y7 s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YPD s t ev ->YlM s t bs tx msg fence first(fun _ _=>True) ->Y1r s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
pose proof(YiJf s t ev Cells)as Pre.
destruct(YhEl s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp Nest X Hp Hi Pre(Y0c t ev))as(Keep&_).
pose proof(YhEo s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp Nest X Hp Hi Pre(Y0c t ev))as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End QcR4.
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
Import QTd QKa Qb3 QvH Qan QlE Qey QaL QN Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiJj sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->Yam x bs pl rows n bo arr tx log builder msg fence first ->YlM x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h&old&fresh&warm&L).
pose proof(Yde x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
pose proof(Y1t x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Yde x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_&_&Top).
apply(fresh_low _ _ _ _ Out);unfold YA in Cell;lia.
Qed.
End QcR5.
Module QcR6.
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
Import Qlt QbdG QC9 QTd Qbcx QKa Qbcw Qbcs QGb QcM5 QvH Qan Qao QbI Qgy Qcm Qakm QlE Qey QQ Qac QcR5 QN Qae Qas Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiJk sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->Yd2 x bs pl rows n bo arr tx log builder msg fence first ->Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ YlM x z bs tx msg fence first sel.
Proof.
intros Floor Out(RM&Cache&Idx).
split;[|exact(YiJj sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h&old&fresh&warm&L).
pose proof(Yde x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(YrP x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(Yde9 x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
Qed.
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiJl builder(x:S):= (((Ylk e x ev ev ev ev ev ev rec watch/\ (Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ YlM e x bs tx msg fence first sel)) /\ Yad x ev/\Y7 x) /\record_words e x rec).
Lemma YiJm builder second early:w2n rec<=w2n watch ->mapped e ->Yb5 e Yc2 Yc1 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y5X(creation_cut early second)e(YiJl builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply YgZk;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as((((_&Cell) &Ix&Pack) &Buf&Ga) &Words).
destruct(YgYj x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
destruct(YiJk sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz&Step).
assert(Empty:Qlt.Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(YiN e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgaY e en second _ M Layout(YgZZ early second e en f args Visit))as ScratchE.
destruct(YgZn en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(YgZl x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgZm entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi5y entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi5z entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End QcR6.
Module QcR7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QbYa QqN QZ QT QkW Qd3 QiP Qaa Qao Qcd QbI QzK QaU QfJ Qbm QQ QjG Qir Qac Qaq QJ QbD Qab Qaj Q8r QlC QN QG QdY Qak Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YTa(o:S)ev rec q(x:S):=cellP x ev rec q(memory o q) /\Yad x ev/\Y7 x.
Lemma YiJn(start x z o:S)site ev rec args p ls rt r q:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec q ->YTa o ev rec q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YTa o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap(_&_&Rx&N32&N40)((Sx&Bank&Cell) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Hz q Rx N32 N40)Cell)]].
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.
Lemma YiJo(start o e pre:S)f ev r: (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yh f)e ->Yl e=Yl o ->Yad o ev ->Y7 o -> (forall rec q,YH ev ->w2n rec+104<=w2n ev ->YeN ev rec q ->Ye3 ev rec q ->cellP o ev rec q(memory o q) ->forall site name args,Ydx Yic name=true ->name<>strlit "extend_memory" ->YN site name args ->YcQ(Ydz(Yh f))e(YTa o ev rec q)site name args) ->evaluate(Ydz(Yh f),e)=(r,pre) ->YaZ r ->YPD o pre ev.
Proof.
intros Kind M Site Eq Buf Arena Writers Run Flow rec q Fr Gap Clear Hand C.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(MG:Yx e=Yx o)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ae:Y7 e).
{ unfold Y7,YaH in*;rewrite(f_equal snd MG:globals e=globals o);exact Arena. }
assert(Empty:forall y:S,Qlt.Yfk o y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgQJ o ev ev ev ev ev ev rec q Fr Gap Clear Hand(fun _=>True)(fun _ _ _ _=>Logic.I)e pre f r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Cell) &_) &B&A)Enter Eval Good.
assert(Keep:YTa o ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgZ YgO _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
exact(YiJn start x z o site' ev rec args p ls rt out q(proj1 M)Root H(path_mapped _ _ _ _ Me At)Fr Gap Clear(conj Cell(conj B A))Enter Eval Good).
- exact(Writers rec q Fr Gap Clear Hand C site name args W Ne Here x p ls rt out z At(conj Cell(conj B A))Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data o e ev rec q _ MG C))Logic.I) (conj(Yed o e ev MG Buf)Ae)).
Qed.
End QcR7.
Module QcR8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 Qc1z QKa QGb QqN QZ QcLy QiP Qaa Qao QzK QaU Qqf QQ Qir Q0p Qaq QJ QcR6 QcR7 QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiJp(start x z:S)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap((Sx&_) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
intros i Le;unfold Yj;apply Hz;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;try(intro Alias;apply(f_equal(@w2n 64))in Alias);first[rewrite !Yo in Alias by(change(dimword 64)with 18446744073709551616;lia)|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia)];lia.
Qed.
Lemma YiJq sel(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec q ->YiJl e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiJl e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear((((_&Cell) &Ix&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiJn start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiJp start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(Yi5Q start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as((D&B&Keys&Writes) &_).
assert(Empty:Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj _ _))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
- pose proof(proj1(proj1(proj1 Cell)))as Ex.
pose proof(proj1(proj1(proj1 Cz)))as Ez.
exact(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first x z(conj Ex Ix)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A)))).
- exact(YiN e x z _ _ _ _ _ sel Pack(YhO4 sel start x z ev rec site args p ls rt r bs tx msg fence first Cs Root Here Mx Fr Gap(proj1 Cell)Buf Ga Enter Body Fl)).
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
Import Qlt QBJ QKa QdU QZ QT QcLz QcM2 QcM4 QcM8 Qoo Qan QaF Qaa Qao Qgy Q4F Qqf QsJ QQ Qa9 Qac QT5 Qai Qaq QJ QbD QcR6 QcPS QY QN QkG QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiJr sel q input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcQ(creation_prefix false)e(YiJl e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Index&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi3W input ctxt s0 k lower a u e x ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5W start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(YsY a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yi5r input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YJZ input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- refine(YiN e x z _ _ _ _ _ sel Pack _).
refine(YiN x c z _ _ _ _ _ sel(Yph x c _ _ _ _ _ sel eq_refl)_).
exact(YiFW sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yw7 bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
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
Import Qlt QC9 QBJ QbZ0 Qc1w Qbbt QKa Qbcs QGb QLm QQh QcM8 QkW Qd3 Qan QaF Qao Qgy QfJ Qcm Q4F Qbm QQ Qa9 Qac Qai QJ QcR8 QcR9 QcR6 Q8r QY QN QG Qri Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiJs sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeN ev rec q ->Ye3 ev rec q ->cellP e ev rec q(memory e q) ->YiJl e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ YlM e x bs tx msg fence first sel).
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0(Ix&Lx);split.
- exact(YgRZ x z _ _ _ _ _ _ _ _ _ _ _ _(proj1 D0)Ix).
- exact(YiN e x z _ _ _ _ _ sel Lx(YhNz x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(YgZa e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiJm e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(YiJq sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiJr sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfk e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Ix(Yph e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma YiJt sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->YPD e pre ev/\record_words e pre rec/\ Yd2 pre bs pl rows n bo arr tx log builder msg fence first/\ YlM e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(YiJs sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(YkJ e ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydy in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Watch _ Cls Hand Cell)as(((_&Result) &_) &Words).
exact(conj Words Result).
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
Import QBJ QKa QdU QGb QcM8 Qaw Qd5 Qan QaF QbI Qah Qgy QbEz Qcm Qbm Qtj Qqe Qqf QQ QbF Qac Qai QJ Qab Qaj QcR4 QfJ Q8r QcRA QcR2 QeK QY QN QG Qri Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiJu root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Y1r a pre ev rec tail/\YPD a pre ev/\record_words e pre rec/\ Yd2 pre bs pl rows n bo arr tx log builder msg fence first/\ YlM a pre bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Chain pre r Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YiJt(fun _ _=>True)input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells&Words&Index&Pack).
assert(Q:YPD a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
rewrite<-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _(f_equal(@Yx HostMemory.HostMemory)Ea)Cell). }
pose proof(YiN a e pre _ _ _ _ _ _(Yph a e _ _ _ _ _ _ Ea)Pack)as Pass.
exact(conj(YiJi a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass) (conj Q(conj Words(conj Index Pass)))).
Qed.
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
Import Q8r QBJ QZZ QKa QdU QGb QT QkL QbZ Qd5 QaF QfE QbI Qah Qgy QaU Q4F Qqe QaN QQ QbF Qac Qai QJ Qab Qaj QcRB QcOV QtP QcR2 QeK QY QN QG Qri Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Definition YiJv(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:Prop:=forall pre caller ls rt mid,evaluate(creation_prefix d,e)=(None,pre) ->Yx pre=Yx caller ->caller_path Yjy(YDi d)caller(YfF d)e ->QJ.entry_call caller(strlit "generic_create")(creation_args d)YbT ls rt ->reached(YfF d)e YbT(set_locals ls(dec_clock caller)) ->Y21 caller(set_locals ls(dec_clock caller))mid t r ->Y1r a pre ev rec tail ->YPD a pre ev ->record_words e pre rec ->Yd2 pre bs pl rows n bo arr tx log builder msg fence first ->YlM a pre bs tx msg fence first(fun _ _=>True) ->Y1r a t ev rec tail.
Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first builder d r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YJH d e ev rec ->evaluate(YfF d,e)=(r,t) ->Yah r ->YiJv a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r ->Y1r a t ev rec tail/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YaB t ev rec).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow After.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
split.
2:{ intros ex Eq;subst r.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiD7 input ctxt s0 k lower a u e t d ev rec _ D U P Site Handler Body Low Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[exact St|discriminate Bad]. }
pose proof(YiJu root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRe e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(proj1(Prefix t _ Early eq_refl)).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Index&Pack).
exact(After pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Index Pack).
Qed.
Lemma YiJw root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) -> (forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec ->evaluate(YfF d,e)=(r,t) ->Yah r ->YiJv a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r) ->Y97 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfF d)by(rewrite Kind;destruct d;reflexivity).
unfold Y97;rewrite Decl.
assert(Exit:forall e t r,reached Yz a(YfF d)e ->Yl e=Yl a ->evaluate(YfF d,e)=(r,t) ->Yah r ->Y1r a t ev rec tail/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YaB t ev rec)).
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
End QcRC.
Module Q6w.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw Q9p QC9 QY8 QKa QbgH QdU QGb QZ QT QkL QcLR QcM2 QcMb QcMf Qoo Qd3 Qan QaF Qaa QbL Qao Qbp QaG Q6L Qgy QfJ Qkt QsJ QQ Qa9 Qac QyU QVb QT5 Qai Qaq QJ QcPS QfU QY QN QkG SiteTracker QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Definition creation_cells(a x:S)ev:=forall rec q,YH ev ->w2n rec+104<=w2n ev ->YeN ev rec q ->Ye3 ev rec q ->(forall i,List.In i Ykb ->q<>(ev+n2w i)%w) ->cellP a ev rec q(memory a q) ->cellP x ev rec q(memory a q).
Definition Ys9(a e o:S)ev rec bs pl rows n bo arr tx log builder msg fence first(x:S):=qbb o ev rec x/\creation_cells a x ev/\record_words e x rec/\ Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ YlM a x bs tx msg fence first(fun _ _=>True).
Lemma YiJx(a e o x z:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->qbb o ev rec z -> (forall q,w2n rec<=w2n q ->memory z q=memory x q) ->creation_cells a x ev ->record_words e x rec ->creation_cells a z ev/\record_words e z rec.
Proof.
intros Fr Gap Ix Iz High Quiet Words.
split.
- intros rec' q Fr0 G Cl Hand Away C.
pose proof(Quiet rec' q Fr0 G Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _(eq_trans(High q(proj1(proj2(proj2 Cl))))(proj2(proj2 Cell))))).
assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YiJy input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YE h ev ->empty_word h ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhQ(before_mark gc_m1 YbT)h(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(Ix0&Quiet&Words&Index&Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Yi3m input ctxt s0 k lower a u h o ev rec gc_m1 YbT site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi85 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YsY a u h x z gc_m1 YbT site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
assert(Phase:YHl true x tx addr).
{ destruct(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(Ygl x bs tx addr(proj2(proj2 Index))(Yi5L x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res. }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymg bs tx msg fence first h c addr(Yvk h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(Yi5r input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_&Post&_).
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YJZ input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz). }
destruct(YiJx a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiN a x z _ _ _ _ _ _ Pack _).
refine(YiN x c z _ _ _ _ _ _(Yph x c _ _ _ _ _ _ eq_refl)_).
exact(YiFW(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yw7 bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End Q6w.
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
Import QcMY Qtj QX2 QC9 QBJ QZZ Qc1w Qbbt QKa QGb QLm QZ QU QkL QWZ Qd5 QGa Qgy QaU QfJ QSL Qbm QaN QQ QbF Qac QJ Qab Qaj QcRC QcR2 QcR1 QcR4 Q8r QeK QN Qri Qas Qa6 Q6w QbwM QbYe QbYc QbwV Q6L.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiJz(a mid t:S)ev rec tail:Yl t=Yl mid ->Y1r a mid ev rec tail ->Y1r a t ev rec tail.
Proof.
intros E;unfold Y1r,YiJX,YDI,Yj.
now rewrite(f_equal memory E:memory t=memory mid).
Qed.
Lemma YiK0(s t:S)ev rec root stack tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y7 s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->creation_cells s t ev ->YlM s t bs tx msg fence first(fun _ _=>True) ->Y1r s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Keep:Y3m s t ev).
{ intros x Own High.
destruct(Y8s s root stack ev rec tail l hp x Nest X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp Nest X Hp Hi x Own High)as(_&Hand&_).
exact(proj2(proj2(Cells rec x Fr Gap Cls Hand Away Cell))). }
pose proof(YhEn s t ev rec tail l Fr Gap X(fun x=>Cells rec x Fr Gap)Keep)as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
Lemma YiK1 root stack tail l(a mid post w:S)ev rec bs tx msg fence first r:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->creation_cells a mid ev ->YlM a mid bs tx msg fence first(fun _ _=>True) ->Yl post=Yl mid ->mapped post ->evaluate(QGa.after_started,post)=(r,w) ->YaZ r ->Y1r a w ev rec tail.
Proof.
intros Nest X Arena Chain Quiet Pass E M Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Q:creation_cells a post ev).
{ intros z q F G Cl H Away C.
exact(cellP_data mid post _ _ _ _(f_equal(@Yx HostMemory.HostMemory)E)(Quiet z q F G Cl H Away C)). }
apply(YiK0 a w ev rec root stack tail l bs tx msg fence first Nest X Arena Chain).
- intros z q F G Cl H Away C.
exact(Y3V _ post w ev z 1 _ q _ started_tail_checked M F G(proj1 Cl)(Q z q F G Cl H Away C)Run Flow).
- destruct(YkJ a ev rec 112 Fr Gap(proj1 X)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydy in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qa6.Ydy in E0;change(dimword 64)with 18446744073709551616 in*;cbn[Ykb List.In]in I;intuition lia. }
pose proof(proj1(proj1(Q rec _ Fr Gap Cls Hand Away Cell)))as St.
refine(YiN a mid w _ _ _ _ _ _ Pass _).
refine(YiN mid post w _ _ _ _ _ _(Yph mid post _ _ _ _ _ _ E)_).
exact(YhNz post w _ _ _ _ _ _(refund_stack _ post w ev rec 1 _ started_tail_checked M Fr St Run Flow)).
Qed.
Definition YiK2(a mid:S)ev rec tail bs tx msg fence first(rr:option(result 64)):Prop:= (creation_cells a mid ev/\YlM a mid bs tx msg fence first(fun _ _=>True)) \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) \/ (exists ex,rr=Some(Exception(strlit "EvmErr")ex))) /\ Y1r a mid ev rec tail).
Definition YiK3(a e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:Prop:=forall en mid rr,reached(YfF d)e YbT en ->evaluate(YbT,en)=(rr,mid) ->Yah rr ->YPD a en ev ->record_words e en rec ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->YlM a en bs tx msg fence first(fun _ _=>True) ->YiK2 a mid ev rec tail bs tx msg fence first rr.
Lemma YiK4 root stack l(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->mapped e ->Yah r ->YiK3 a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder ->YiJv a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r.
Proof.
intros Nest X Arena Chain Me Flow Body pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Ix Pass.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZv d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YPD a en ev).
{ intros c q Fr Gap Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr Gap Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YiN a pre en _ _ _ _ _ _ Pass(Yph pre en _ _ _ _ _ _ Eq))as Pn.
clear Eq.
pose proof(fun rr Call F=>Body en mid rr At Call F C W Index Pn)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- apply(YiJz a mid t ev rec tail Back).
destruct(Step _ Throw eq_refl)as[(Q&P)|(_&Result)];[|exact Result].
exact(YiK0 a mid ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q P).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWZ.frame_set_var mid _ val _).
apply(YiJz a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q&P)|([Eq|(ex&Eq)] &Result)].
+assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiK1 root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t post w _ Hs Tail)as(ret& ->).
refine(YiJz a mid w ev rec tail _ Result). rewrite(QGa.started_skip post w ret Hs Tail). exact F.
+discriminate Eq.
Qed.
End QcRD.
Module QKJ.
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
Import QgW QdU QZ QU Qan Qgy QBa QN Qdm Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YWS(w:S)bs pl rows n bo arr tx log builder msg fence first:Ywk w msg ->Yd2 w bs pl rows n bo arr tx log builder msg fence first ->Ybw w bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\ exists m ca sender sp fp,Ya w(strlit "cm")m/\ Yj w m 32=panSem.Word ca/\Yci w bs tx msg fence first ca/\ Yj w m 16=panSem.Word sender/\Ycv bs tx msg fence first w sender/\ Ya w(strlit "child_mark")sp/\Ya w(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros(b&pl0&rows0&n0&bo0&arr0&t&log0&builder0&f&i&m&ca&sender&sp&fp& (R0&_&Fields&Links) &_&Floor&Cm&Addr&K&Snd&Key&Rest) (R&_&Reads).
pose proof R as(hp&_&_&_&Ptr&_&_&_&Tx&Fence&Msg&Bound&B&T&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&B0&T0&_).
rewrite B in B0;injection B0 as<-;rewrite T in T0;injection T0 as<-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
assert(Move:forall k,Yci w bs tx msg f i k ->Yci w bs tx msg fence first k).
{ intros k(Al&Low&X& (h&old&fresh&warm&P&A&L&G&_&_&_&_&Tail) &Own).
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))). }
exists m,ca,sender,sp,fp.
refine(conj Cm(conj Addr(conj(Move ca K)(conj Snd(conj _ Rest))))).
destruct Key as[L|H];[now left|right;exact(Move sender H)].
Qed.
End QKJ.
Module QcRE.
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
Import QbZO QgW Qbi7 QUl QxL Qbfi Qbf8 QKa QdU QE2 Qb3 QeB QT QD4 QU QcLK Qan QaF Qah Qvg Qgy QQ QbO Qa9 Qac Qai QJ Qab Qaj Qcv QcPS QY QN Qar Qdm QG QaT QbA Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiK5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Ybw s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Yd2 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&Read&Floor&Links) (_&Gap).
refine(conj R(conj _ Read)).
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh _ Tx Member)as(pre&item&post&ListEq& (Slot&Size&_)).
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Links _ Member)as(h&row&H&Cell&Tr).
pose proof(proj2 Slot)as Field.
rewrite Field in Cell;injection Cell as Eq.
pose proof(Floor _ _ Member Field)as Bound.
pose proof(Ya8 s hp h item row(proj1(proj1 Group item It))(proj1 Tr)Eq)as Same;subst row.
exists hp,item;refine(conj Ptr(conj Slot(conj(conj(proj1(proj1 Group item It))(proj2 Tr))(conj Size _)))).
lia.
Qed.
Theorem YiK6 input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->YsK en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YX1 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:YoB tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(YgSO en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(YgnN en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiK7 input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YlM s t bs tx msg fence first(fun _ _=>True).
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(proj1(YX1 input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J))as Order.
pose proof(YiK5 s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\YlM s z bs tx msg fence first(fun _ _=>True)).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycc g z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YXe input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Ycf g z _ _ _ _ _ _ Keep Created).
- refine(YiN s g z _ _ _ _ _ _(Yph s g _ _ _ _ _ _ E)_).
exact(YiFW(fun _ _=>True)input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor ca(Yw7 bs tx msg fence first g ca Kg(proj1(proj2 L)))Arg(YiT s g _ _ _ _ _ _ _ _ _ _ _ _ IxS(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Ycf z u _ _ _ _ _ _(fun X H=>proj1(Yxq z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(YiK6 input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as Move.
refine(YiN s z t _ _ _ _ _ _ Rz _).
pose proof(YqW z u t _ _ _ _ _(Yxq z u _ _ _ _ _ hp top Frame) (YqW u last t _ _ _ _ _ Move(Ywt last t _ _ _ _ _ End)))as Tail.
intros X Rx;destruct(Tail X Rx)as(Rt&Fix0);split;[exact Rt|].
intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell).
Qed.
End QcRE.
Module QcRF.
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
Import QgW QxL Qc2P QKa QE2 Qbfa QeB QlR QZ QU QcLL QE8 QcLT Qan QaF QQ QbO Qac Qai QJ QcRE QY QN Qdm QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiK8 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) ->YlM s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(YhOg c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YiK7 input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(YiN s e z _ _ _ _ _ _ _(YiN e f z _ _ _ _ _ _ Nonce(Yph f z _ _ _ _ _ _ F))).
assert(Move:YsK s e bs tx msg fence first).
{ refine(YqW s a e _ _ _ _ _(Ywt s a _ _ _ _ _ A)_).
refine(YqW a b e _ _ _ _ _(proj2 Step)_).
refine(YqW b c e _ _ _ _ _(Ywt b c _ _ _ _ _ B)_).
exact(YqW c v e _ _ _ _ _ Marked(Ywt v e _ _ _ _ _ E)). }
intros X Rx;destruct(Move X Rx)as(Re' &W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QcRF.
Module QcRG.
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
Import Qbf QgW Qc22 Qc1w Qc8a QKa QLm Qb3 QT QU Qan Qah Qgy QQ Qac QT5 Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiK9 sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YlM en z bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory z q=memory en q).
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
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof(Ycf en x bs tx msg fence first target(Ya3 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlT x bs tx msg fence first target Cx(proj2(proj2 I)))as(Tx&Bl).
pose proof(YhYJ sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D At U P B(N.le_trans _ _ _ Time Ck)Sponge target Tx Bl eq_refl(proj1 I))as Keep.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q G.
change(memory last q=memory en q).
rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3T input ctxt s0 k x y target _ q sp lower bs pl rows n bo arr tx log builder msg fence first D At(proj1 I)(or_intror Tx)eq_refl Sp G(N.le_trans _ _ _ Low G)U P B(N.le_trans _ _ _ Time Ck)). }
refine(Y5T en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YiN en y last _ _ _ _ _ sel(YiN en x y _ _ _ _ _ sel(Yph en x _ _ _ _ _ sel eq_refl)Keep) (YhNz y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QcRG.
Module QcRH.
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
Import QaC QN9 QVL QgW QKa Qb3 QeY QZ QU QcLl QcLk Qla Qao Qgy Qtj QQ QYh Qbn Qab QN Qau Qae QcI Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_warm_packet sel {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yuy,s)=(None,t) ->YlM s t bs tx msg fence first sel/\ (forall q,w2n Yy<=w2n q ->memory t q=memory s q).
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4c s t ev(Yq r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yq r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yid s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4a en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
split.
- intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiM en bs tx msg fence first O X Rm(Ya3 s en _ _ _ _ _ Entry X Old))as Joined.
assert(Bs:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(Tx:Both tx 72)by(left;left;right;split;reflexivity).
assert(Msg:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yi4b en fin bs tx msg fence first r hp ca(n2w 1)rv Both Bs Tx Msg Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)as(Post&Keep&_).
split.
+exact(Yet t bs tx msg fence first X Both(YhI fin t bs tx msg fence first Both Exit Post)(fun b len I=>or_intror I)).
+intros b len q Part _ _ Cell.
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin), (Keep b len q(or_intror Part)Cell).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
- intros q Hi;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(YeWS en fin hp r ca(n2w 1)rv Re H Lim Me Tab Key V SetCall q Hi).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
Qed.
End QcRH.
Module QcRI.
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
Import Qbw QaD QVL QgW QKa QZ QT QU QkL QcLl Q74 Qla Qao Qbp Qtj QsJ QQ Qkz Qaq QJ Qab Q6w QcRH QfU QjZ QN QkG SiteTracker Q5V Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKA(s z:S)p ls rt rv:mapped s ->QJ.entry_call s(strlit "warm_address")QVL.YoW p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->exists t,evaluate(Yuy,s)=(None,t) /\Yl t=Yl z.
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
unfold Yuy;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Tick,fix_clock_evaluate,Run.
assert(OK:bool_decide(shape_of(ValWord(n2w 0:word 64))=One)=true)by(apply bool_decide_spec;reflexivity). rewrite OK. eexists;split;reflexivity.
Qed.
Lemma YiKB(a e o s:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->YN site(strlit "warm_address")args ->YhQ(before_mark gc_m2 Yhq)s(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
assert(E:x=s/\args=QVL.YoW).
{ change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeNl _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
pose proof(Yi4g s o ev rec site _ M Fr Gap(Yi4f s ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Link)Here s p ls rt r z Route Ix Enter Body Fl)as Iz.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y4D(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKA s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(Yfo s ev rec Ex)as(sp&_&Low&High).
destruct(Y9u s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)as(_&_&It&_).
destruct(creation_warm_packet(fun _ _=>True)s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)as(Pass&Above).
assert(H:forall q,w2n rec<=w2n q ->memory z q=memory s q).
{ intros q I;rewrite<-(f_equal memory Exit:memory t=memory z);apply Above;change(w2n Yy)with scratchStart;lia. }
destruct(YiJx a e o s z ev rec Fr Gap Ix Iz H Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj(YfE t z _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)_)))).
refine(YiN a s z _ _ _ _ _ _ Pack _).
exact(YiN s t z _ _ _ _ _ _ Pass(Yph t z _ _ _ _ _ _(eq_sym Exit))).
Qed.
End QcRI.
Module QcRJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc1w QPE QKa QLm Qat QZ QT Qpa QU Qaa Qao QaM QaH Qcd Q6L Qbm Qkt Qtp QQ Qus Qi0 Q0p Qaj Q6w QlN QN Qaz Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKC(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->Live x ->qbb o ev rec z ->Live z.
Proof.
intros Fr Gap G D B Keep(Ix&Quiet&Words&Idx&Pack)Iz.
assert(Low:YlP x z).
{ refine(conj G(conj D(conj B _))).
intros q H;apply Keep;intros i I;apply YqX;[exact Fr|cbn[Ykb List.In]in I;intuition lia|lia]. }
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F Gp Cl Hand Away C.
pose proof(Quiet rec' q F Gp Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _ _)).
+assert(Eq:forall j,List.In j[8;232] ->Yj z ev j=Yj x ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in J,I;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
intros b c H K;rewrite Eq in H,K by(cbn;auto);exact(proj1(proj2 Cell)b c H K).
+refine(eq_trans(Keep q _) (proj2(proj2 Cell))).
intros i[<-|I];[apply(proj1 Hand);cbn;auto 8|exact(Away i I)].
- intros i L;rewrite<-(Words i L);unfold Yj;apply Keep.
intros j J E;apply(f_equal w2n)in E.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(j<280)by(cbn[Ykb List.In]in J;intuition lia).
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)(fun k _=>f_equal(fun g=>FLOOKUP g k)G)ltac:(now rewrite G)D B(proj2(proj2(proj2 Low))))).
- exact(YiN a x z _ _ _ _ _ _ Pack(YhNz x z _ _ _ _ _ _(refund_memory x z Low))).
Qed.
Lemma YiKD(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(YiKC x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Yp9 o x z ev rec E(proj1 L))).
Qed.
Lemma YiKE(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->Ywc[64;72;184]dst val=true ->Live x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->Live z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1 L)as Ix.
pose proof(YfxG x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiKC x z Fe Gap(proj2(Ybl _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbS _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykb]in In|-*;tauto.
Qed.
Lemma YiKF(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Live x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->Live z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfxF x z o ev rec r Mx Fe Gap(proj1 L)Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1 L)))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEe HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YA0 _(YnQ 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qaz.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9k entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiKC x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykb List.In]in I|-*;tauto.
Qed.
End LocalWrite.
End QcRJ.
Module QcRK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qat Qao Q6L QV6 QbO3 Qtp QQ Qac Q5f Qaq QbD Q6w QcRJ QN Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKG root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YN site f args ->YcQ root h Live site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 L)as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykb List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfxE root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiKC a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap(YfXM c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _ YbO0 r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfx0 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXL Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiKC a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap(YfXN c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
End LocalWrite.
End QcRK.
Module QcRL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR QKa Qbbu Qat Qao Qtp QQ Q0p Qaq QbD Q6w QnA QN QKH QkI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKH root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcP f=true ->YN site f args ->YcQ root h Live site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At L Enter Run Flow.
destruct L as(Ix&Quiet&W&Idx&Pack).
pose proof(proj1(proj1 Ix))as Sx.
pose proof(YXn root h o ev rec site f args M Fr Gap Check Here x p ls rt r z At Ix Enter Run Flow)as Iz.
destruct(YEu root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F G Cl Hand Away C.
pose proof(Quiet rec' q F G Cl Hand Away C)as Cell.
exact(YDv root h ev rec' q _ M Fr G(proj1 Cl)site f args Check Here x p ls rt r z At Cell Enter Run Flow).
- intros i I.
exact(proj2(YgWk root h ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Check Here x p ls rt r z At(conj Sx(W i I))Enter Run Flow)).
- refine(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1 Sx))Idx)_ _ D B Low)).
+intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+apply Keys;now left.
- refine(YiN a x z _ _ _ _ _ _ Pack _).
apply YhNr.
+intros X R;refine(Yjg x z _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
+intros q _ H;exact(Low q H).
Qed.
End LocalWrite.
End QcRL.
Module QcRM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QdU Qat QBu QfK QkL Q7s Qan QaF Qao Qbp QDV Qbm QpX QAF QQ Qa9 Qac Qai Qaq QJ QcOQ Q6w QcRK QcRJ QcRL QcOP QfU QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKI(s t:S)stmt r writers:Yjs YLU(YGn writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Live s -> (forall site f args,writers f=true ->YN site f args ->YhQ stmt s Live site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiKD a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fe Gap)as T.
refine(YET stmt s Live(fun p=>YLU p||arithmetic_read_only(arithmetic_reader 5)p) (YFM(YGn writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdA _(Yb2 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YLU in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXD in Rc;subst q.
exact(YiKF a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiKE a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Yt8;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold YGn in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Yt8.
exact(YiKH a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yt8;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Yt8.
exact(YiKG a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Yt8.
exact(YiKG a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
Lemma YiKJ input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->evaluate(before_mark gc_m1 YbT,h)=(r,t) ->YaZ r ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r Y0V(proj1 YiCk)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
destruct L as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiJy input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End QcRM.
Module QcRN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdU Qcz QuH Qat QjN QBu QkL Q7s Qan QaF Qao Qbp QaU QDn Qbm QaN QQ Qa9 Qac Qai Qaq QJ Qab Qaj QcOQ Q6w QcRM QcRJ QcOP QfU QN QG QTF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKK(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Live y) ->Yjs YLU(YGn arm)yes=true -> (forall u,reached YbT en yes u ->forall site f args,arm f=true ->YN site f args ->YhQ yes u Live site f args) ->reached YbT en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached YbT en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached YbT en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEy _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiKD a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaZ v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiKD a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma YiKL input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbT h Yhq m/\P m/\evaluate(Yhq,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(YiKK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiCk))_(reached_root _ _)Run Flow).
- intros y v;exact(YiKJ input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma YiKM input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall m,reached YbT h Yhq m ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->forall site f args,YPa f=true ->YN site f args ->YhQ(before_mark gc_m2 Yhq)m(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiKL input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCk as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Yhq,m)=(v,y) ->YaZ v ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v YPa K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(YiKK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r YRb M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YRb in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiKD a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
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
Import Qbw QVL QgW QKa Qb3 QT QU QcLe QkL Q7s QcLj QcLm QcMd QcLl Q74 Qoo Qla QaF Qao Qbp QaU Qtj QsJ QQ Qac Qai Qkz Qaq QJ Qab QcRG Q6w QcRI QcRN QfU QjZ QY QN QkG SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiKN input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhQ(before_mark gc_m2 Yhq)s(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4h s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi4W input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site R DRun Low M Fr Gap Here(Yi4m s ev M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Ygf _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf w en bs tx msg fence first ca(Ya3 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiK9(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
pose proof(proj1(Yi4P input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(YiJx a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiN a w z _ _ _ _ _ _ Pack _).
exact(YiN w en z _ _ _ _ _ _(Yph w en _ _ _ _ _ _ eq_refl)Pass).
Qed.
Lemma YiKO input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y73 h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall m,reached YbT h Yhq m ->Yi8B m ev bs tx msg fence first ca ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->forall site args,YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)m(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiKM input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8C input ctxt s0 k lower a u h m ev bs tx msg fence first D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiKB a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiKN input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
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
Import QcLP Qbw QHE QVL QgW QJb Qb3 QT QU QcLe Qan Qaa Qao QaG Qgy Qtj QQ Qa9 QyU Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiKP input ctxt s0 k lower(s z:S)b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->w2n YG<=w2n bs ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yci s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->Yal bs tx ->YE s ev ->QJ.entry_call s(strlit "is_account_alive")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->let q:=set_var(strlit "alive")val(set_locals(locals s)z)in YE q ev/\Yd2 q bs pl rows n bo arr tx log builder msg fence first/\ Yci q bs tx msg fence first ca/\Ya q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev(vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4P input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&_).
pose proof(Ycf en z bs tx msg fence first ca Pass(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
split.
- change(YE z ev);unfold YE.
rewrite(Y7K en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- refine(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Ycf z q bs tx msg fence first ca(Ya3 z q _ _ _ _ _ eq_refl)Cz)_)).
unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Lemma YiKQ(s t:S)ev bs pl rows n bo arr tx log builder msg fence first ca:YH ev ->YE s ev ->gas_step s t ev ->Y1j s t ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yci s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->Yci t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca.
Proof.
intros Fr Act(G&D&B&W)Names Ix Created K.
assert(Outer:Yi59 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCY s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
split;[exact(YTI s t bs tx msg fence first ca Pass Created)|].
unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
End QcRP.
Module QcRQ.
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
Import QaC Qbca Qbcd Qbcg QKa Qb3 Qbcl QeY Qbcp Qbck Qb9i Qb9o QT QU QcLf QcMj Qan QaG Qah Qgy Qtj QQ QbO Qac Qai QJ QgS Qab QnN QY QN Qar QqV QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YiKR sel input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YE s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->YlM s t bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory t q=memory s q).
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(Yph s t _ _ _ _ _ _ Eq)|].
intros q _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycr s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf3i x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoG s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgZ2 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4Q input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxK ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YxK;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgZJ input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi8U a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(YfE y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
2:{ intros cell High.
rewrite(f_equal memory Et:memory t=memory b),(window_high _ _ _ _ _ _ Out cell High), (f_equal memory Ea:memory a=memory y),(Yf3D x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark cell), (f_equal memory Ex:memory x=memory s);[reflexivity|change(w2n Yy)with scratchStart;lia]. }
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiM x bs tx msg fence first O X R(Ya3 s x _ _ _ _ _ Ex X Old))as Joined.
assert(BsO:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(TxO:Both tx 72)by(left;left;right;split;reflexivity).
assert(MsgO:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YgYy x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined BsO TxO MsgO)as(Y&Keep).
pose proof(Yet y bs tx msg fence first X Both Y(fun _ _ I=>or_intror I))as Ry.
split.
- exact(Ya3 b t _ _ _ _ _ Et X(Pass X(Ya3 y a _ _ _ _ _ Ea X Ry))).
- intros base len cell Own _ Bound InCell.
assert(Same:memory y cell=memory x cell).
{ apply(Keep cell cell);split;[lia|exists base,len;exact(conj(or_intror Own)InCell)]. }
destruct Ry as(hy&_&_&_&PtrY&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in PtrY;rewrite H in PtrY;injection PtrY as<-.
destruct(Bounds base len Own)as(_&_&EndB).
unfold YA in InCell.
rewrite(f_equal memory Et:memory t=memory b),(window_low _ _ _ _ _ _ Out cell), (f_equal memory Ea:memory a=memory y),Same,(f_equal memory Ex:memory x=memory s);[reflexivity|lia|lia].
Qed.
End QcRQ.
Module QcRR.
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
Import QbaH QgW Qbca QKa Qb3 QT QU QcM2 Qan QSf QaG Qah Qgy Qtj QQ QbO Qa9 Qac QT5 Qai Qaf QJ QcRQ QcPS Qfn QnN QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YiKS sel input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YE en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->YlM en z bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycf en e bs tx msg fence first target(Ya3 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi5r input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Ycf e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWf mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YE x ev).
{ change(YE mid ev);unfold YE;rewrite(YtR e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YMm e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YiKR sel input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoG mid x _ _ _ _ eq_refl Bk)Ixx)as(P2&High).
pose proof(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlT e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
split.
- pose proof(YiFW sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
refine(YiN en e z _ _ _ _ _ _(Yph en e _ _ _ _ _ _ eq_refl)_).
refine(YiN e mid z _ _ _ _ _ _ P1 _).
refine(YiN mid x z _ _ _ _ _ _(Yph mid x _ _ _ _ _ _ eq_refl)_).
exact(YiN x last z _ _ _ _ _ _ P2(Yph last z _ _ _ _ _ _ Frame)).
- intros q H;rewrite(f_equal memory Frame:memory z=memory last),(High q H).
exact(YJZ input ctxt s0 k e mid value q sp lower bs pl rows n bo arr tx log builder msg fence first D Root(proj1 Ie)target(or_intror Tx)eq_refl Sp H ltac:(lia)U P Get ltac:(lia)).
Qed.
End QcRR.
Module QcRS.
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
Import Qbw QbcE QVL QgW QKa Qb3 QT QU QkL QcLi QcMl QcLw QcLv QcLm QcMd QcLl Q74 Qla Qcq QaF Qao Qbp QaG QaU Qtj QsJ QQ QbO QfH Qac Qai Qbn Qkz Qaq QJ Qab QcRO QcRP QcRR Q6w Qbv QfU QjZ QY QN QkG SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiKT input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)s(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4h s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi4U input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site R DRun Low M Fr Gap Here(Yi5K input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YE w ev).
{ destruct(Yi4c s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YE;rewrite(f_equal globals Exit:globals w=globals endw), (YYd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKP input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKQ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf x en bs tx msg fence first ca(Ya3 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YiKS(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass&High).
destruct(Yi8X input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_&Post&_).
destruct(YiJx a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q&WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(YiN a x z _ _ _ _ _ _ Pack _).
exact(YiN x en z _ _ _ _ _ _(Yph x en _ _ _ _ _ _ eq_refl)Pass).
Qed.
Lemma YiKU input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y73 h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiKO input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiKT input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qbw QY8 QgW QxL QKa QdU Qb3 QeB QT QU QkL QcLK QFk QB0 QcLS QcMm Qyq Qan QaF Qao Qbp Qgy Qkt Qtp QsJ QQ QbO QfH Qac Qai Qaq QJ QcNW QcRE Q6w QfU QY QN QkG Qdm SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiKV(x:S)child bs pl rows n bo arr tx log builder msg fence first:YIZ x child msg ->Yd2 x bs pl rows n bo arr tx log builder msg fence first ->Ybw x bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\ exists sender,Ya x(strlit "sender_address")sender/\Ycv bs tx msg fence first x sender.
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
Lemma YiKW input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhQ root h(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Bank&Quiet&Words&Ix&Pack)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YO5 x site _ args p ls rt Here Enter)).
- exact(proj2(YsY a u h x z Ytf Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8Y h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKV x child bs pl rows n bo arr tx log builder msg fence first(YiAP h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjZ(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yeg x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdU.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Ycf x c _ _ _ _ _ _(Qb3.Ya3 x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qkt.qbb o ev rec z).
{ refine(Yi3s input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Yp9 o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))). }
destruct(Yfo x ev rec(proj1(proj1 Bank)))as(sp&Sp&LowSp&Hi).
destruct(Yi3Z input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post&High).
destruct(YiJx a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q&W).
pose proof(proj1(YX1 input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(YiK5 z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(YiN a x z _ _ _ _ _ _ Pack _).
refine(YiN x c z _ _ _ _ _ _(Yph x c _ _ _ _ _ _ eq_refl)_).
exact(YiK7 input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QcRT.
Module QcRU.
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
Import QgW QU QkL Q4Z Qyq QcMd Qla QaF Qbp QaU QQ Qac Qai Qaq QJ Qab QcNW QcRS QcRT Q6w QcOf QcOg QfU QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiKX input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first in Q t \/exists m last,reached YbT en Yc4 m/\Q m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last/\ (exists child,YIZ m child msg) /\ (forall site args,YN site(strlit "increment_nonce")args ->YhQ(before_mark Ytf Yc4)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y73 en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbT en Yhq w ->YiDS msg a w ev).
{ intros w At;exact(proj2(YiDU input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbT en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YIZ h child msg).
{ intros branch h At Kind;refine(YiDR msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDT msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiKW input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiKU input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r D U P Site R Body Low M Gap Sender Arg Key Link Init(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce Yc4 m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End QcRU.
Module QcRV.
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
Import QKa QBZ Qlm QqG QT QcLU QkW Qaw QaF Qao Qbp Qah QQ QfH Qac Q0p Qai Qgq Qaq QJ Q6w QfU Qps QY QnA QN QkG SiteTracker Qds QG Qox.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKY input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhQ(before_mark mark body)h(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
pose proof(Yi3x input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yw5 _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdM8 start a Yz lower site' x args Map(Qaw.Yab _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKv(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YXU(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSf(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia. }
destruct(YiJx a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz&Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+intros key I;cbn[YmO List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(YiN a x z _ _ _ _ _ _ Pack _).
apply YhNr;[|intros b _ L;exact(Keep b L)].
intros X R;refine(Yjg x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yy1 List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcRV.
Module QcRW.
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
Import QgW Qcz QuH QjN Qku QU QkL Q7s Q4Z Qyq QcLW Qla QaF Qbp QaU QDn Qbm QaN QQ Qac Qai QJ Qab Qaj QcRU QcRV Q6w QcOT QcRM QcRJ QY QN QG QTF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ytf Yc4).
Theorem YiKZ input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first in Q t \/exists h z w last v,reached YbT en Yc4 h/\Q h/\Yl t=Yl z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yio w/\Q w/\ evaluate(Yio,w)=(v,last) /\Yl t=Yl last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiKX input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaZ v ->Q pre).
{ intros pre v Prefix Good.
refine(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v YUJ YiCu Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiKY input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first Ytf Yc4 site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ytf(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w Yc4 h/\ reached YbT en(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq Yio(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YEy _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiKD a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiKD a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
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
+exfalso;exact(YiCv w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End QcRW.
Module QcRX.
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
Import QgW QzQ QU QkL QcMY Q4Z Qyq Qla QaF Qtp QQ Qac Qai QJ QcOl QcRW QcRD Q6w QtP QcR2 QBa QY QN QG Qri.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKa input ctxt s0 k lower(a u e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->w2n rec+104<=w2n ev ->YJH d e ev rec ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) -> (forall w last v,reached Yz a Yio w ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Y1r a last ev rec tail) ->YiK3 a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder.
Proof.
intros D start U P Site Handler Body Low Me Gap(_&_&Setup)Journal Sender Child en t r At Run Flow Cells Words Index Pass.
destruct(YZv d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj Words(conj Index Pass)))).
intros c q Fr G Cl Hand _;exact(Cells c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(YiKZ input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)as[(_&Q&_&_&Pack)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ left;exact(conj Q Pack). }
assert(F:Yq1 r).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiDf input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1 Live)))Call Rest F)as Launch.
right;split.
- destruct Cases as[(_&Ret)|(_&Err)];auto.
- refine(YiJz a last t ev rec tail Exit(Child w last v(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Iw Launch Test _)).
destruct Cases as[(-> &_)|(-> &Err)];auto.
Qed.
End QcRX.
Module QcRY.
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
Import QdU QZ Qyq Qd5 Qla QaF QbI Qah Qqe QQ QbF Qac Qai QJ Qab QcRX QcRC QcRD Q6w QtP QcOk QcR2 QBa QeK QY QN QG Qri QdS QkR Qa0 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKb root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) -> (forall d e,reached Yz a(YfF d)e ->Yl e=Yl a ->forall w last v,reached Yz a Yio w ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Y1r a last ev rec tail) ->Y97 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Child.
refine(YiJw root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready _).
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
refine(YiK4 root stack l a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r Nest X Arena Chain Me Flow _).
exact(YiKa input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder D U P Site At Body Low Me Gap Ctx Journal Sender(Child d e At Eq)).
Qed.
End QcRY.
Module QcRZ.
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
Import QxL QKa QdU QE2 QeB QZ QU QE8 QcLc Qyq Qd5 Qla QaF QbI Qah Qqe QQ QbF Qac Qai QJ Qab QKJ QcRD QcRF Q6w QcRY QtP QcR2 QBa QeK QY QN QkG QG Qri QdS QkR Qa0 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKc root stack tail l input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Y1r a last ev rec tail.
Proof.
intros D start U P Root Rd Body Cut Nest X Arena Chain Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YWS w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4J w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
assert(Any:Yi4I w).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;auto 8. }
pose proof(proj1(Yi4M input ctxt s0 k lower a u w last e ev rec ex D U P Root Rd Body Cut Fr Gap Any Bank Run))as Bz.
destruct(Yi4K msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(YoA w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
pose proof(YiK8 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as Step.
destruct(YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_&_&_&_&_&High).
destruct(Yfo w ev rec(proj1(proj1 Bank)))as(q&Q&Low&Cap).
rewrite Sp in Q;injection Q as<-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
pose proof(proj1(YiJx a e e w last ev rec Fr Gap Bank Bz Above Quiet Words))as Cells.
refine(YiK0 a last ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells _).
refine(YiN a w last _ _ _ _ _ _ Pack _).
refine(YiN w s last _ _ _ _ _ _(Yph w s _ _ _ _ _ _ Frame)_).
refine(YiN s z last _ _ _ _ _ _ Step _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
intros O R;split;[|intros;now rewrite(f_equal fst Data:memory last=memory z)].
refine(proj1(YgPE z last bs tx msg fence first Data _ _ O R)).
- now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w).
- now rewrite Bl,B,(f_equal be Frame:be s=be w).
Qed.
Lemma YiKd root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) -> (forall d e,reached Yz a(YfF d)e ->Yl e=Yl a ->forall w last,reached Yz a Yio w ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(None,last) ->Y1r a last ev rec tail) ->Y97 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Normal.
refine(YiKb root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w last v Hit Live Launch Run[->|(ex& ->)].
- exact(Normal d e At Eq w last Hit Live Launch Run).
- exact(YiKc root stack tail l input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex D U P Site Hit Body Low Nest X Arena Chain Journal Live Launch Run).
Qed.
End QcRZ.
Module QcRa.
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
Import QgW QxL Qbfh QKa QdU QeB QZ Qhg QU QcLK QE8 Qyq Qd5 Qla QaF Qaa Qao QbI Qah Qtp Qtj Qqe QQ QbF QcOY Qac Qai QAI QJ Qab QKJ QcRD QcRE QcRF Q6w QcRZ QtP QcOZ QcR2 QBa QeK QY QN QkG QG QIb Qri QdS QkR Qa0 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKe input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(None,mid) ->exists child z last rv,reached Yz a Yfw z/\ YYQ z ev rec child(n2w 2) /\YiX z(strlit "csnap"::YfT) /\ Y7 z/\Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first z/\ Ywk z msg/\evaluate(Yfw,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDA w mid ev rec(proj1 Mw)(proj2(YiAM w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDB w s msg Frame Seed Launch)as Start.
destruct(YWS s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4F s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4G input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhE e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiK8 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1(YhE e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiJx a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj(YZj input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ pose proof(proj1(YX1 input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
refine(conj Iz(conj Q(conj W(conj(YiK5 z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YiN a w z _ _ _ _ _ _ Pack(YiN w s z _ _ _ _ _ _(Yph w s _ _ _ _ _ _ Frame)Step)). }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a Yfw z _ D Root Visit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Ycf s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
Lemma YiKf root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) -> (forall d e,reached Yz a(YfF d)e ->Yl e=Yl a ->forall z child last rv,reached Yz a Yfw z ->YYQ z ev rec child(n2w 2) ->YiX z(strlit "csnap"::YfT) ->Y7 z ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->Ywk z msg ->evaluate(Yfw,z)=(Some(panSem.Return rv),last) ->Y1r a last ev rec tail) ->Y97 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Opened.
refine(YiKd root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w mid Hit Live Launch Run.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiKe input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Fr Gap Journal Live Launch Run)as(child&z&last&rv&Vis&Bind&Keys&Ga&Lz&Seed&Test&Exit).
exact(YiJz a last mid ev rec tail Exit(Opened d e At Eq z child last rv Vis Bind Keys Ga Lz Seed Test)).
Qed.
End QcRa.
Module QcRb.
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
Import QDI QgW QKB QA3 Qc2F Qc2G QMn QFp QdU QE2 Qb3 Qr2 Qat QZ QT QcP Qch QcK Qjd Qaa Qao QaG Qah QbK QQ QbO Qac Qai QAl Qaf QJ Qab QY QN Qdm QG Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:Qat.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YiKg input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->YsK pre entry bs tx msg fence first ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Ready final/\YsK pre final bs tx msg fence first.
Proof.
intros D start U P R Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhOT pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Ycf entry p _ _ _ _ _ _(Ya3 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yggl input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(YqW pre entry p _ _ _ _ _ Prior(Ywt entry p _ _ _ _ _ E))as Initial.
pose proof(YhOU input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as Rel.
refine(YhOQ pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YhOO pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(Yhu(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbI _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YftS input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(YqW pre p t _ _ _ _ _ Initial(Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Section Start.
Context(bs pl rows n bo arr tx log:word 64).
Context(builder:Qat.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKh input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Tables entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->YsK entry final bs tx msg fence first.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(Id:YnX entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Init)))as Fields.
unfold Ygg;split;apply Fields;cbn[tx_rows List.In];tauto. }
exact(proj2(YiKg entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr cm sender recipient out D U P R(Ywt entry entry _ _ _ _ _ eq_refl)Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh(conj Init Id)J From To A C)).
Qed.
End Start.
End QcRb.
Module QNv.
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
Import Qbfe Qbff QZ Qhg QT Qa2 QU Qc1 QQ Qne QAI QJ Qab Qaj Qnb QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiKi {F} root(start z t:state 64 F)m ev rec ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start Yfw z ->evaluate(Yfw,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yh guestFn_frame_open)en/\Yl en=Yl z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yjd entry cr ev rec(n2w 2)m/\ (forall a,~YJ4 cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
intros M Cm Kind Sc Ev Cur Reach Run.
destruct(Ygge root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y5h en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbPh en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:YiX ready(strlit "csnap"::YfT))by(unfold YiX,Ya;rewrite L;exact Sc).
destruct(Yggf root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Sp&O&S&A&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold Yjd.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj _(conj Call End)).
intros a H;rewrite(Other a H);now rewrite W.
Qed.
End QNv.
Module QcRc.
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
Import QxL QJO QJP QA3 Qbg9 Qbg8 QdU QE2 Qb3 QeB QZ Qhg QU QE8 Qan QaF Qaa QbL Qao Qbj Qah QQ QbO Qac Qai QAI QJ Qab QKJ Q6w QcRb QNv QBa QY QN Qar QkG QG QIb Qae Qba Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKj input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log builder msg fence first m v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a Yfw z ->YYQ z ev rec m(n2w 2) ->YiX z(strlit "csnap"::YfT) ->Y7 z ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->Ywk z msg ->evaluate(Yfw,z)=(Some(panSem.Return v),last) ->YsK z last bs tx msg fence first/\ (forall q,w2n rec<=w2n q ->memory last q=memory z q).
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena(Bank&_&_&Ix&_)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(YWS z bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(Yfo z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiKi Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoA z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yo by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(Yfa z op entry _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At DRun Call)).
split.
2:{ assert(Mode:Yzn entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Yghu input ctxt s0 k lower entry final child cr m out D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_&_&Keep&_).
intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,Yo in Hi by lia;lia]. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YiKh bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out D U P Entry Call TimeE Low Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
refine(YqW z entry last _ _ _ _ _ _(YqW entry final last _ _ _ _ _ Final(YgPE final last _ _ _ _ _ End _ _))).
- intros X R;split;[exact(proj1 Switch X(Ya3 z op _ _ _ _ _ E X R))|].
intros ptr len Part _ q Cell.
destruct R as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len Part)as(_&_&Roof).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YA in Cell;lia.
- rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End QcRc.
