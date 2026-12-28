From Candidate Require Import ProofBatch0086 ProofBatch0105 ProofBatch0095 ProofBatch0079 ProofBatch0100 ProofBatch0101 ProofBatch0099 ProofBatch0090 ProofBatch0089 ProofBatch0054 ProofBatch0009 ProofBatch0000 ProofBatch0066 ProofBatch0035 ProofBatch0016 ProofBatch0004 ProofBatch0055 ProofBatch0023 ProofBatch0042 ProofBatch0014 ProofBatch0047 ProofBatch0005 ProofBatch0027 ProofBatch0092 ProofBatch0058 ProofBatch0019 ProofBatch0006 ProofBatch0003 ProofBatch0045 ProofBatch0007 ProofBatch0083 ProofBatch0080 ProofBatch0036 ProofBatch0026 ProofBatch0057 ProofBatch0063 ProofBatch0022 ProofBatch0046 ProofBatch0084 ProofBatch0056 ProofBatch0081 ProofBatch0018 ProofBatch0028 ProofBatch0012 ProofBatch0011 ProofBatch0024 ProofBatch0015 ProofBatch0025 ProofBatch0078 ProofBatch0091 ProofBatch0097 ProofBatch0041 ProofBatch0062 ProofBatch0082 ProofBatch0013 ProofBatch0067 ProofBatch0044 ProofBatch0096 ProofBatch0075 ProofBatch0034 ProofBatch0077 ProofBatch0020 ProofBatch0102 ProofBatch0094 ProofBatch0093 ProofBatch0070 ProofBatch0001 ProofBatch0085 ProofBatch0059 ProofBatch0030 ProofBatch0051 ProofBatch0052 ProofBatch0037 ProofBatch0060 ProofBatch0038 ProofBatch0040 ProofBatch0053 ProofBatch0069 ProofBatch0073 ProofBatch0068 ProofBatch0043 ProofBatch0010 ProofBatch0076 ProofBatch0072 ProofBatch0098 ProofBatch0033 ProofBatch0049 ProofBatch0061 ProofBatch0088 ProofBatch0087.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Stdlib Require ZArith.

Module Qc12.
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
Import QjY QaLV QaIv QaEI QauF Qa8v QbrD QeD QGm Qvg Quw Qas QY QT Qgw Qan QaK QZ QaE QQ Qa6 QbS Qab Qai QJ QaW Qac QN QG QgS.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Theorem YfPb input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
evaluate(Yz,s)=(None,t) ->
(YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
Yj t ev 32=Yj s ev 32 /\YdV s t ev rec.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
pose proof(Yisy input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log)as Pay.
pose proof(proj1(proj1(proj1(proj1(proj2 B)))))as St.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- refine(Yg7m 255(or_intror(or_introl eq_refl))main start s t ev rec St Site Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yl s)ev);rewrite <-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+ refine(proj2(YbQb 255(or_intror(or_introl eq_refl))main start s t ev rec(ev+n2w 32)%w St Site Fetch Ms Fr Gap _ _ Run)).
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
* intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yj y ev 32=Yj(Yl s)ev 32);rewrite <-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+ destruct(YcxE input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_ & _ & _ & Saved).
destruct(YdPy input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_ & _ & _ & High).
intros p([(i & I & ->)|Hi] & Diff).
* apply Saved;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
* exact(High p Hi).
Qed.
End Qc12.

Module Q5F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW QhR QaHx QdA QY Qgw Qb8 Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE QbQ Qa5 QQ QbZ QbS Qcy Qbp Qab QaH Qor QJ Qac QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.

Lemma Yeom {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Ycc s ->
Yal Yap s=true ->evaluate(YU,dec_clock s)=(None,t) ->
YbL start s ->Y7 s ->YBO s base credit ->credit<=30000002 ->
source_work YI YU(dec_clock s)=Some j ->~YbM(dec_clock s)t j ->
eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start Yz en ->reached YU(dec_clock s)Yz en ->Yab s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yaw s ev rec ->Ydp s ev ->
eval en Yan=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->
(YD u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
Yj u ev 32=Yj en ev 32 /\YdV en u ev rec) ->YAz t base /\YDJ s t credit.
Proof.
intros M At On Run(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeF s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YU(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlC _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ynt(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:Ydp s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=Ybj(Ya2(dec_clock s))pc)in *.
pose proof(YlC _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call)as((Eu & Ru & Pay) & Len & Watch).
assert(Et:YD t ev)by(unfold YD;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Obs:YdV s t ev rec).
{ intros a H;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Watch a H). }
split.
- refine(Ya0w s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yrs s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
exact Len.
- intros _ _ _ _ _.
destruct(YHh(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YbuW s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yl t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Q5F.

Module QaG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qpa QdA Qcc QaE QbS Qq7 Qbq QN QjL Qbh Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

Lemma YaVa {F}(start s en:state 64 F)child top tail:
YbL start s ->YaK s child top tail ->
scratchStart<=w2n top ->YjD s en ->
YaK en child top tail /\Yi9 child top tail.
Proof.
intros(c & r & frames & root & stack & Live & Nest & Ch & _)Current Lo(High & Keys & _).
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold YD in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(Ylb s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(YaJ _ _ _ Nest))as Geo.
split;[|exact Geo].
destruct Current as(Act & Cur & Old).
split;[rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|]].
change(w2n Yy)with scratchStart in High.
refine(YaEM s en _ _ _ _ Old _ High).
intros f I;exact(proj2(YadK _ _ _ _ Geo Lo f I)).
Qed.
End QaG2.

Module QapL.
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
Import QFK QY QT QU QZ Qap QaE QQ Qqk QN Qbh QgS QGL Qa7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Lemma YcL1 {F}(s t:state 64 F)ev:
mapped s ->YG ev ->YD s ev ->evaluate(Yo2,s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run.
destruct(eval s _)as[[[w]|v|k i]|];try discriminate Run.
destruct(negb _)eqn:B in Run.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;reflexivity. }
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(r & z & Body & ->).
set(en:=unary_entry s(strlit "amount")(n2w 183600))in *.
destruct(Yj en ev 64)as[reg]eqn:R;destruct(Yj en ev 72)as[bank]eqn:K;destruct(Yj en ev 192)as[spill]eqn:S.
exact(YgQb en z ev reg bank spill(n2w 183600)r(proj1 M)Ev eq_refl
(YcQ1 en ev M Fr)(conj R(conj K S))Body).
Qed.

Lemma YesI {F}(s t u:state 64 F)parent child:
mapped s ->YG parent ->YD s parent ->Ya s(strlit "child")child ->
w2n child+280<=w2n parent ->evaluate(YS6,s)=(None,t) ->
evaluate(Yo2,t)=(None,u) ->spendable u parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Ev Kid Gap E Refund.
pose proof(YP _ _ _ _ E M)as Mt.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:Yali parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fn:FLOOKUP(code s)(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(Var Local(strlit "child"))child _ Fn Kid E)as(r & z & B & ->).
set(en:=unary_entry s(strlit "child")child)in *.
assert(K:Ya en(strlit "child")child)by reflexivity.
destruct(YcLh en z parent child r Ev K Sep B)as(Gl & Add & Keep).
assert(Ez:YD z parent)by(unfold YD;rewrite Gl;exact Ev).
refine(N.le_trans _ _ _(YcL1(set_locals(locals s)z)u parent Mt Fr Ez Refund)_).
change(spendable z parent<=spendable en parent+spendable en child).
destruct(Add 64(or_introl eq_refl))as(p & c & P & C & T).
assert(S:Ybh z parent 192=Ybh en parent 192).
{ unfold Ybh,Yj;rewrite Keep;[reflexivity|intros i I];intro Eq;apply(proj1(Qa7.Ydg parent 192 i ltac:(vm_compute;reflexivity)ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)))in Eq;destruct I as[<-|[<-|[<-|[]]]];discriminate Eq. }
unfold spendable;rewrite S.
assert(L:Ybh z parent 64<=Ybh en parent 64+Ybh en child 64)by(unfold Ybh;rewrite T,P,C;apply YaE0).
lia.
Qed.
End QapL.

Module QapM.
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
Import Qd6 Q8i QadU Qas Qgb QY QT Qyl QBk QuS QZ Qap QaE Qm4 QaV Qa0 QQ QYE QwA QdS QdX Qqk Qcf QJ QxF Qamb Qjt QN Qbh QgS QRe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgIK(s t:S)ev rec r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
w2n rec+104<=w2n ev ->YkO s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ev(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
Bound(Fit & Side)Width Run Flow i Small.
specialize(Side base cap B Cap);unfold Yh3,Ybh in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yj;apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia)Width Run).
+ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
unfold Ylg;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq).
unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YfQi(s t:S)args ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
w2n rec+104<=w2n ev ->YkO s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(YgIK en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(YgIK en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Theorem YdSw(s t:S)p ev rec r:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t ev 32=Yj s ev 32 /\spendable t ev=spendable s ev.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
pose proof(YdSH s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bu:YkO u ev rec).
{ apply(Yyu s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i).
{ intros i Small;transitivity(Yj u ev i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YWd 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YWd 1],u)=(r,t))in Push];
eapply(YfQi u t _ ev rec r Mu Fr(proj1 Iu)Gap Bu);eassumption.
- unfold Yj;apply Scratch.
+ rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|].
unfold spendable,Ybh;rewrite !Keep by auto;reflexivity.
Qed.
End Result.
End QapM.

Module Qap2.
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
Import QapL QapM QabQ QapJ Q8i QadU Qas Qcj QFK QY QT Qyl QWy QU QBk QZ Qap QaE QbQ Qm4 Qpb QQ Qqk QaH QN Qay Qbh QgS QKb QV2 QRe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Theorem YfW8(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->YkO u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
YHj u t parent previous bs tx msg fence first /\
Yj t parent 32=Yj u parent 32 /\spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above.
split.
{ exact(YesE s u t child parent previous r bs pl rows n bo arr tx log buf msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow). }
assert(Valid:YxA u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ya39 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Ya1K a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YP _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YKC a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Word:forall q,scratchStart<=w2n q ->YzZ parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YKC a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }

destruct(YdSw bs pl rows n bo arr tx log builder msg fence first c t Yy8 parent previous r
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len & Pay).
rewrite Len,Pay;split.
{ unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret & last & Body & ->);exact Name. }
assert(Keep:forall p,YG p -> spendable a p=spendable u p).
{ intros p(Lo & Hi & _);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybh,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(YesI a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qap2.

Module Qaps.
Import asm.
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

Import QY Qyl Qah QU Qce Qow QuS Qm5 QZ Qap QbV Qbw QaE QJ8 QQ QwA Qqk QJ QN QyE QQ9 QbU QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64).
Context(Gap:w2n prev+104<=w2n parent).
Context(Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) -> Good s -> Good t).
Lemma YjHr(s t:S):
YG parent ->mapped s ->(w2n parent)+32<dimword 64 ->Ywl s scratchStart(w2n prev) ->
evaluate(YrJ,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(Yao7 s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
apply(KeepGood s t);[|exact Gi].
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
intros i I;unfold Yj;apply K;right;destruct I as[<-|[<-|[<-|[]]]];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdGP(s t:S)r:
mapped s ->YG parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(YiF,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
apply(KeepGood s t);[|exact Gi].
intros i I;unfold Yj;apply HK;destruct I as[<-|[<-|[<-|[]]]];rewrite Off by lia;lia.
Qed.
Lemma YjHp root(start s t:S)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart(w2n prev))) ->
evaluate(YiG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->Ywl u scratchStart(w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yji u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YkE u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u(Some q)Pick Flow)).

- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(YjHr u t Fr
(YP _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.

Theorem YdGO root(start s t:S)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG parent ->YD s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart(w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YjHp root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq YiG YiF,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Prefix M)as Mu.

assert(Ev:YD u parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YdGP u t _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.

End Dispatch.
End Qaps.

Module Qapt.
Import asm.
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

Import Qaps QY QoZ Qah QU QTm Qce Qow QuS Qap QaE QJ8 QQ Qqk Qac QN QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):Yl t=Yl s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma failed_creation_choice(s t:S)child empty o:
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160<>panSem.Word(n2w 0) ->
(forall x u,Yl x=Yl s ->Ya x(strlit "child")child ->
evaluate(Yji,x)=(o,u) ->Good u) ->
evaluate(YiG,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YRH=Some(ValWord(n2w 1)))by(unfold YRH;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[YiG YdO]iota beta zeta in(match YiG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YRH Yafy other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(Yafy,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s |+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YaUh,x))as[r v]eqn:Choice;injection Body as <- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(Ykx 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(Ykx 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(Ykx 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(Ym5 _ _ _ _(QU.Ybc x _ _(n2w 160)Cx)E)as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite T in Choice.
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Choice)].
Qed.

Theorem YdGN(s t:S)child empty r:
mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160<>panSem.Word(n2w 0) ->
YG parent ->YD s parent ->
(forall x u o,Yl x=Yl s ->Ya x(strlit "child")child ->
evaluate(Yji,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(YiG,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C R=>Arms x z o E C R F)B F). }
change(evaluate(Seq YiG YiF,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Prefix M)as Mu.

assert(Ev:YD u parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YdGP parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qapt.

Module Qaru.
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
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.
Import Q3J QWu QbRC QFK Qayg.
Import Qajm.
Lemma YgBo {F} state_fee op args(s t:state 64 F)r:
evaluate(Y2v(YbZO state_fee)(Panop op args),s)=(r,t) ->
(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists amount,eval s(Panop op args)=Some(ValWord amount).
Proof.
intros E Good;set(arg:=Panop op args:exp 64).
assert(A:exists v,eval s arg=Some v).
{ unfold Y2v in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;fold arg in E.
destruct(eval s arg)as[v|]eqn:R;[eauto|injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad]. }
destruct A as(v & R);assert(Word:exists w,v=ValWord w).
{ unfold arg in R;cbn[eval]in R;destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(EVERY _ _)in R;[|discriminate R].
destruct(pan_op _ _)in R;[injection R as <-;eauto|discriminate R]. }
destruct Word as[w ->];exists w;exact R.
Qed.
Theorem YgG5 {F}(s t:state 64 F)fee op args ev rec tail r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
evaluate(Y2v(YbZO fee)(Panop op args),s)=(r,t) ->(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch G Run End;destruct(YgBo fee op args s t r Run End)as(amount & A).
destruct(YiU8 s t fee _ amount ev rec tail r M Ch G A Run End)as(C & W);split;[exact C|lia].
Qed.
End Qaru.

Module QarS.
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
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qcc QBa.
Import Q3J QWu QbRC QFK Qayg.
Import Qaru Qajm QalS Quv QOE Qpp Q8c Qag Qcv Qac.
Definition Ybrd {F} ev rec tail(p:prog 64):=forall(s t:state 64 F)x,
mapped s ->YaK s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")x),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Lemma YfUy {F}(s t:state 64 F)ev rec tail:Yx t=Yx s ->YaK s ev rec tail ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof. intros Same Ch;destruct(YrG s t ev rec tail Same Ch);split;auto;lia. Qed.
Lemma Ygps {F} ev rec tail k sh e q:@Ybrd F ev rec tail q ->@Ybrd F ev rec tail(Dec k sh e q).
Proof.
intros H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
destruct(YrG s(set_var k v s)ev rec tail eq_refl Ch)as(Ce & W).
destruct(H(set_var k v s)u x M Ce B)as(Cu & Less).
lazymatch goal with |-YaK ?last _ _ _ /\_=>destruct(YrG u last ev rec tail eq_refl Cu)as(Ct & Wt)end;split;[exact Ct|lia].
Qed.
Lemma Ygpw {F} ev rec tail p q:Ylk no_reads p=true ->@Ybrd F ev rec tail q ->@Ybrd F ev rec tail(Seq p q).
Proof.
intros Check H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(YfUy s t ev rec tail(Yf6 _ YgZ p Check _ _ _(proj1 M)P)Ch).
- destruct(YrG s u ev rec tail(Yf6 _ YgZ p Check _ _ _(proj1 M)P)Ch)as(Cu & Wu).
destruct(H _ _ _(YP _ _ _ _ P M)Cu E)as(Ct & Less);split;[exact Ct|lia].
Qed.
Lemma YjHx {F} ev rec tail name key sh args q:
@Y8A F name ->@Ybrd F ev rec tail q ->@Ybrd F ev rec tail(DecCall key sh name args q).
Proof.
intros Pure H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite(proj1 M)in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[o|]z]eqn:B;[destruct o as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[r u]eqn:Q in E;injection E as -> <-.
lazymatch type of Q with evaluate(_,?st)=_=>destruct(YrG s st ev rec tail(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B)Ch)as(Ce & We);
destruct(H st u x(YP _ _ _ _ B M)Ce Q)as(Cu & Less)end.
lazymatch goal with |-YaK ?last _ _ _ /\_=>destruct(YrG u last ev rec tail eq_refl Cu)as(Ct & Wt)end;split;[exact Ct|lia].
- injection E as -> -> <-;eapply YfUy;[|exact Ch];exact(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B).
Qed.
Lemma Ygpt {F} ev rec tail fee op args q:Yi9 ev rec tail ->@Ybrd F ev rec tail q ->
@Ybrd F ev rec tail(Seq(Y2v(YbZO fee)(Panop op args))q).
Proof.
intros Geo H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Y2v(YbZO fee)(Panop op args),s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(YgG5 s t fee op args ev rec tail _ M Ch Geo P(or_intror(ex_intro _ x eq_refl))).
- destruct(YgG5 s u fee op args ev rec tail _ M Ch Geo P(or_introl eq_refl))as(Cu & Wu).
destruct(H _ _ _(YP _ _ _ _ P M)Cu E)as(Ct & Less);split;[exact Ct|lia].
Qed.
Theorem Yidh {F} ev rec tail:Yi9 ev rec tail ->@Ybrd F ev rec tail(Yh guestFn_create_finish).
Proof.
intro Geo;apply Ygps,Ygps,Ygpw;[reflexivity|].
apply Ygpw;[reflexivity|].
apply YjHx;[exact(YbCj(strlit "words_of")eq_refl)|].
apply(Ygpt _ _ _ false);[exact Geo|].
apply(Ygpt _ _ _ true);[exact Geo|].
intros s t x M Ch E;exact(False_rect _(YbW1 s t x(proj1 M)E)).
Qed.
End QarS.

Module QafQ.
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
Import QCJ QY QT QarS Qeq Qcc QQ Qbq QN QjL Qbh QgS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YeVt {F}(en z:state 64 F)child rec tail err:
mapped en ->YaK en child rec tail ->Yi9 child rec tail ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
spendable z child<=spendable en child.
Proof.
intros M Ch Geo Run.
pose proof(proj2(Yidh child rec tail Geo en z err M Ch Run))as Bound.
destruct(Ybcp en child z err M(proj1 Ch)Run)as(_ & _ & _ & Keep).
pose proof(proj1(Yag3 _ _ _ Geo))as Roof.
destruct Geo as(Fr & Gap & Old).
assert(Same:Ygp z tail=Ygp en tail).
{ apply(Y4E en z tail _ Old).
intros a(Sep & _);apply Keep;intros i I;apply YSA;[exact Sep|exact Roof|cbn in I;lia]. }
assert(Bit:YgO z child rec=YgO en child rec).
{ unfold YgO,Ybh,Yj.
rewrite !Keep;[reflexivity| |].
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !YvO in Eq by lia;lia. }
change(spendable z child+1+YgO z child rec+Ygp z tail<=
spendable en child+1+YgO en child rec+Ygp en tail)in Bound.
lia.
Qed.
End QafQ.

Module QafR.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q2r QFK QY QT QU Q7q Qyf QHd QTF Qap QaJ QaF Qak QaE Qoj QQ Qbq QN Qbh QgS QGL QcZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.

Theorem YkBk {F}(s t:state 64 F)child:
mapped s ->YG child ->YD s child ->evaluate(Yck7,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yj en child 64)as[reg]eqn:R;destruct(Yj en child 192)as[spill]eqn:S.
pose proof(YeC en child 64 reg Ev(Yca en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(YeC en child 192 spill Ev(Yca en child 192 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
rewrite(Yb3A en child reg spill R S);exact(YkBl en z child reg spill rv Ev G D Body).
Qed.

Theorem YiZy {F}(s t:state 64 F)child err:
mapped s ->YG child ->YD s child ->Ya s(strlit "err")err ->evaluate(Ydru,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(Var Local(strlit "err"))err _ Fn Err Run)as(rv & z & Body & ->).
set(en:=unary_entry s(strlit "err")err)in *.
destruct(Yj en child 64)as[reg]eqn:R;destruct(Yj en child 184)as[spent]eqn:S.
pose proof(YeC en child 64 reg Ev(Yca en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(YeC en child 184 spent Ev(Yca en child 184 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
destruct(Ydyb en z child spent reg err rv Ev eq_refl D G Body)as(Zero & _).
pose proof(Yf5i en z child spent reg err rv Ev eq_refl D G Body)as Spill.
unfold spendable,Ybh;change(memory z(child+n2w 64)%w)with(Yj z child 64)in Zero;rewrite Zero,Spill,R;cbn;lia.
Qed.

Theorem YeX9 {F}(s t:state 64 F)child err empty:
mapped s ->YG child ->YD s child ->Ya s(strlit "err")err ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Yc4O,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Empty Run.
destruct(YKe _ _ _ _ Run)as(v & Refill & End).
destruct(YKe _ _ _ _ End)as(w & Halt & Clear).
destruct(YgP4 s v child M Fr Ev Refill)as(Gv & Wv).
assert(Ev':YD v child)by(unfold YD;now rewrite Gv).
assert(Errv:Ya v(strlit "err")err).
{ unfold Ya;rewrite(Ylc _ Yck7 eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(Yf5h v w child err(YP _ _ _ _ Refill M)Fr Ev' Errv Halt)as(Gw & Flag & Ww).
assert(Ew:YD w child)by(unfold YD;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(YKe _ _ _ _ Clear)as(z & A & B).
destruct(Ybi _ _ _ _ A)as(_ & G).
destruct(Ybi _ _ _ _ B)as(_ & J).
assert(Ez:YD z child)by(unfold YD;rewrite G;exact Ew).
destruct(YbE _ _ _ _ _ _(Ydy _ _ _ 120 Ew) (EmptyW:eval w(Var Global(strlit "evm_empty"))=_)A)as(_ & _ & X).
destruct(YbE _ _ _ _ _ _(Ydy _ _ _ 128 Ez) (eq_refl:eval z(panLang.Const(n2w 0))=_)B)as(_ & _ & Y).
pose proof(YkBk s v child M Fr Ev Refill)as A1.
pose proof(YiZy v w child err(YP _ _ _ _ Refill M)Fr Ev' Errv Halt)as A2.
assert(Keep:spendable t child=spendable w child).
{ unfold spendable,Ybh,Yj;rewrite !Y,!X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity. }
lia.
Qed.
End QafR.

Module Qdxt.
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
Import QaFi QblE Qr2 Qtj QafQ QafR Qas QY QT QU QOw Q7q QAU QTF QZ Qap Qs9 Qcc QaE Qoj QaD QQ Qbq Qac Qag QN Qbh QgS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Theorem YhXt(s en z h last t:state 64 F)child err empty rec tail:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
YaK s child rec tail ->Yi9 child rec tail ->
spendable t child<=spendable s child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Chain Geo.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(YbNC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Yb8p head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).
destruct(Yarn h u Mh Restore)as(e & w & E & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
pose proof(YeX9 u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
assert(U:spendable u child=spendable h child).
{ unfold spendable,Ybh,Yj;destruct Fr as(L & Roof & _).
change(w2n child+280<=2965299200)in Roof.
pose proof(proj1 High)as Hhi;change(forall a,scratchStart<=w2n a ->memory u a=memory h a)in Hhi;rewrite !Hhi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Pre;exact M).
assert(Eq:Yx en=Yx s)by(change(Yx(Yl en)=Yx(Yl s));now rewrite Pre).
pose proof(proj1(YrG s en child rec tail Eq Chain))as Ce.
pose proof(YeVt en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(Yl t)child<=spendable(Yl s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(Yl h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.
End Handler.
End Qdxt.

Module Qdxu.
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
Import Qdxt QaHy Qab5 Qae7 Qr2 Qtj Qas QY QU Qjq Qcz QZ Qap Qcc QaE QaD QQ Qbq QJ QN Qbh QgS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Theorem YiqP(s en mid:state 64 F)child message empty rec tail:
code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s Yco en ->Ya en(strlit "kind")(n2w 2) ->
Ya en(strlit "child")child ->Ya en(strlit "msg")message ->
evaluate(Yco,en)=(None,mid) ->
YaK en child rec tail ->Yi9 child rec tail ->
returned_deposit s en mid child message \/ spendable mid child<=spendable en child.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Chain Geo.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(Ydpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm & Pres) & (High & Keys & _) & Replay & Records & Pass).
pose proof High as Hhi.
change(forall a,scratchStart<=w2n a ->memory mid a=memory en a)in Hhi.
destruct Fr as(L & Roof & _);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybh,Yj;rewrite !Hhi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(YaqP _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhXt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en d done h last mid child err empty rec tail Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Chain Geo).
Qed.
End Prefix.
End Qdxu.

Module QbO7.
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
Import QGw QapI Qa4p Qdxu Qae7 Qr2 Qtj Qada Qafz Q45 Q6g Qb9 Qpa QabQ Qa27 QTz Qas QY QU Qjq Qcz Qow QZ Qs9 Qcc QaE QaD QQ QOg Qbq QJ Qac Qag QbA QN QgS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Definition YcsI(s z:S)child rec parent prev message result:Prop:=
exists en mid,reached finish_body s Yco en /\Yl en=Yl s /\
Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child /\Ya en(strlit "msg")message /\
evaluate(Yco,en)=(None,mid) /\Live en /\G en /\
(~YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->
spendable mid child<=spendable s child /\G mid /\YaDA en mid child /\Yfe en mid tx msg /\Yj mid child 160<>panSem.Word(n2w 0) /\
Yb1 en mid bs tx msg fence first /\Yqj en mid bs tx msg /\
exists u last,reached finish_body s YdO u /\
Ya u(strlit "child")child /\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")message /\
Yl u=Yl(Ye2 mid parent prev) /\
evaluate(YdO,u)=(Some result,last) /\ Yl last=Yl z /\
Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\
YHj s u parent prev bs tx msg fence first).

Theorem YcYc(before s z:S)child rec parent prev message result rest:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(finish_body,s)=(Some result,z) ->
YaK s child rec((parent,prev)::rest) ->Yi9 child rec((parent,prev)::rest) ->
YcsI s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord(J & ev & r & p & pr & k & m & (_ & _ & (empty & Empty) & _) & _) (_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)Flow Run Chain Geo.
destruct(creation_cut s z child rec parent prev message result(proj1 M)Flow Cur A Link Run)
as(en & mid & Path & Frame & K & Ch & Ms & Pre & Next).
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge _)))))))).
intro Fail.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
assert(Ae:YD en child)by(change(YD(Yl en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal(@globals _ _)Frame:globals en=globals s);exact Empty).
assert(Eq:Yx en=Yx s)by(change(Yx(Yl en)=Yx(Yl s));now rewrite Frame).
pose proof(proj1(YrG s en child rec _ Eq Chain))as Ce.
split.
{ destruct(YiqP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty rec _(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre Ce Geo)
as[Normal|Pay].
- exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))).
- change(spendable mid child<=spendable(Yl s)child);rewrite <-Frame;exact Pay. }
destruct(Yck6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre)
as[Normal|(Gm & High & Records & Flag & Pres & Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
refine(conj Gm(conj High(conj Records(conj Flag(conj Pres(conj Replay _)))))).
assert(Hi:forall a,scratchStart<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(proj1 High a H(YJ6 child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yj mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold Yj;apply Hi;rewrite Yq by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists u,last;refine(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _))))))))).
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite Yq by lia;lia.
- refine(YeA s en u _ _ _ _ _(Ya1 _ _ _ _ _ _ _ Frame)_).
refine(YeA en mid u _ _ _ _ _ Pres _).
exact(YeA _ _ _ _ _ _ _ _(proj1(YayS mid parent prev bs tx msg fence first))
(Ya1 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yj;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
pose proof(YPm s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
exact(proj2(Replay(proj1(Yx8 s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yj;rewrite Mu0;apply Hi;rewrite Yq by lia;lia.
Qed.
End Switch.
End QbO7.

Module QcIL.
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
Import Qci8 Qa4p Qap2 Qapt QbO7 Qada Qafz Q6g Qpa QabQ Q8i QadU QTz Qas QY QZ QaE QbQ Qm4 Qpb QQ QKc QOg Qcf Qac QaR QN Qbh QgS Qet.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiIH(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->YkO s parent prev ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YcsI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YHj s z parent prev bs tx msg fence first /\
Yj z parent 32=Yj s parent 32 /\ spendable z parent<=spendable s parent+spendable s child.
Proof.
intros M0 B0 E0 R0 F0 T0 N0;split.
{ refine(proj1(YfXf before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M0 B0 E0 R0 F0 _ N0)).
destruct T0 as(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed).
exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(fun H=>proj2(Failed H)))))))))). }
revert M0 B0 E0 R0 F0 T0 N0.
intros M Bank(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink)Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed)Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(Ybjz s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(YJ6 child a Fc(or_intror L)))).
assert(St:Ya0 mid child rec).
{ split;[unfold YD;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YaJW s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(YyU s en mid bs tx msg(Yx8 s en bs tx msg Frame)Replay
(YPm s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:Yez bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-.
exact(Y6o s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y6o s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YP _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U : globals u=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
set(Credit:=fun y:S=>Yj y parent 32=Yj s parent 32 /\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yl z));rewrite <-End;change(Credit last).
refine(YdGN parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybh;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yab x parent).
{ apply(Yio mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Ye2 mid parent prev));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YkO x parent prev).
{ apply(Yyu s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(YfW8 mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above)as(_ & Len & Pay).
unfold Credit;split.
- rewrite Len;unfold Yj;rewrite MemX;apply Slot;lia.
- assert(P:spendable x parent=spendable s parent).
{ unfold spendable,Ybh;rewrite <-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yj;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybh,Yj;now rewrite MemX).
lia.
Qed.
End QcIL.

Module QaoQ.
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
Import Qnr Q9E QCq QY QT Qanj Qaor QU Qxo Qyr Q82 Qm5 QZ Qap Qf7 QaE Qm4 QQd QQ Q1j QP2 QxN QqM Qab Qjz QaH QTV Qbq Q9B QJ QbA Q3t QeX Qaa QN QyE QaoF Qay Qbh QgS QKb Qad Qbl Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition YbvK(parent a:word 64):Prop:=
a=(parent+n2w 88)%w \/a=(parent+n2w 64)%w \/a=(parent+n2w 192)%w.
Theorem YgAH {F}(s t:state 64 F)parent child hp:
let P:=YbvK parent in
mapped s ->YG parent ->w2n child+280<=w2n parent ->YD s parent ->Ya s(strlit "child")child ->
Yo s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->a<>(parent+n2w 96)%w) ->
Yiy s parent P ->Yuh s P ->
evaluate(Yc0,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros P M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbQ9 Yc0 s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaQ YI Yc0 s)as(k & W).
destruct(YBG _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(en:=YaLl s child)in *;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof Ev as Evc;change(YD en parent)in Evc.
assert(Ch0:Ya en(strlit "child")child)by reflexivity.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:Yali parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yfb0 en z parent child rv(proj1 Me)Evc Ch0 Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Yca en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(YbxB en u parent P Fr Prefix Own)as Owned.
pose proof(YgxN s u last parent hp rv P M Fr Ev Hp Hi Band Pub Away Union(Yn _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
assert(Same:spendable z parent=spendable u parent).
{ unfold spendable,Ybh,Yj;rewrite Back,(Keep _(or_intror(or_introl eq_refl))),(Keep _(or_intror(or_intror eq_refl)));reflexivity. }
change(spendable z parent<=spendable en parent+spendable en child);rewrite Same;exact Credit.
Qed.

Theorem Yfb6 {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yc0,u)=(None,t) ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run.
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(P:=YbvK parent).
assert(Where:forall a,P a ->w2n parent<=w2n a /\w2n a<>w2n parent+96).
{ intros a[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->a<>(parent+n2w 96)%w).
{ intros a A Eq;specialize(Where a A);subst a;rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab & kk & nn & oo & cc & sz & st & Htab & Ready & Order0 & OwnLog & Bound & Later & Clear).
pose proof Order0 as(_ & O0 & N0 & K0 & Tb).
assert(Log:Yiy u parent P).
{ destruct OwnLog as(l & data & count & cap & Slot & Vec & Ll & Top & Pos & Fit & Span & Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(j & J & ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:Yuh u P).
{ pose proof(Yb5S u parent previous(Yev u parent previous Pk))as Own0.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
assert(D0:Qanj.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yc0w u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yb5t u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(Yas1 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A.
exact(Yc10 u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yajn u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite <-Etab;unfold Y8;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(YddO u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:Ymt en tab kk nn oo cc sz st).
{ refine(YSZ u en tab kk nn oo cc sz st Ready(YbN _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n Yy)with scratchStart;lia|unfold YEm,Ysv;lia]. }
exact(YgAH u t parent child hp Mu Fr Above(proj1(proj1 I))Ch Ptr Limit
(fun a A=>or_intror(High a A)) (or_introl eq_refl)Away Log Union Run).
Qed.
End QaoQ.

Module Qdxv.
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
Import Qtj QaoQ QapM QabQ Q8i QadU Qc0O QabO Q9E Qas QY Qyl QU QBk QuS Qm5 Qap Qf7 Qm4 QQ QwA QTV QeX QN QgS Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YkNz(head u v:state 64 HostMemory.HostMemory)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YkO u parent previous ->Yj u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(YkE,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
YHj u v parent previous bs tx msg fence first /\
Yj v parent 32=Yj u parent 32 /\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
split.
{ exact(YgVH head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok). }
unfold YkE in Arm.
destruct(YoZ Yc0 YtA _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yzi;cbn;tauto);exact Zero).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
destruct(YdSw bs pl rows n bo arr tx log builder msg fence first c v YtA parent previous o
(or_intror eq_refl) (YP _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(Len & Pay).
rewrite Len,Pay;split;[apply Fields;unfold Yzi;cbn;tauto|].
exact(Yfb6 u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ).
Qed.
End Qdxv.

Module QcIM.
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
Import Qap2 Qaps Qtj Qada Qb9 Qdxv QabQ Qcub Qa27 Q8i QbTi QadU Qct6 QTz Q9E QbM Qas QY Qcz Qf7 QaE QbQ Qm4 QQ QKc QalU QOg QwA Qqk QTV QJ Qac Qni QeX QN QQ9 QdO Qbh QgS Qet.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YjGB(head before s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent previous kind message rest result:
Yq9 before s child rec parent previous kind message rest ->
kind<>n2w 2 ->YkO s parent previous ->mapped s ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
YHj s t parent previous bs tx msg fence first /\
Yj t parent 32=Yj s parent 32 /\ spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Pl Bo Gs Ready Flow Run.
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
set(builder:=BuilderKeyBuffer buf)in *.
set(G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog).
pose proof Stack as(Ev0 & Cur0 & _);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:YkO u parent previous).
{ apply(Yyu s u parent previous);[intros;unfold Yj;now rewrite Mem|exact Bank]. }
assert(Initial:YHj s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(YeA s(Ye2 s parent previous)u _ _ _ _ _
(proj1(YayS s parent previous bs tx msg fence first))
(Ya1 _ _ _ _ _ _ _ Frame)).
- intros;unfold Yj;now rewrite Mem.
- intros;unfold Yj;now rewrite Mem. }

set(Credit:=fun z:S=>Yj z parent 32=Yj s parent 32 /\ spendable z parent<=spendable s parent+spendable s child).
assert(Arms:forall p v o,(p=Yji \/p=YkE) -> reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
(YHj s v parent previous bs tx msg fence first /\ Credit v) /\(o=None ->Ywl v scratchStart(w2n previous))).
{ intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(YdUK head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
assert(H:YHj u v parent previous bs tx msg fence first /\ Yj v parent 32=Yj u parent 32 /\
spendable v parent<=spendable u parent+spendable u child).
{ destruct Which as[->| ->].
- exact(YfW8 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok Above).
- exact(YkNz head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Ok).
}
destruct H as(Out & Len & Pay);split;[exact(Yb95 s u v _ _ _ _ _ _ _ Initial Out)|].
unfold Credit;unfold spendable,Ybh,Yj in Len,Pay |- *;rewrite Mem in Len,Pay;auto. }
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- refine(YahC s last t _ _ _ _ _ _ _(eq_sym End)_).
refine(Yg0Q s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
intros p v o W J E F;destruct(Arms p v o W J E F)as((H & _) & D);auto.
- change(Credit(Yl t));rewrite <-End.
change(Credit last).
refine(YdGO parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
+ intros x y Same;unfold Credit,spendable,Ybh;rewrite !Same by(cbn;tauto);auto.
+ intros p v o W J E F;destruct(Arms p v o W J E F)as((_ & H) & D);auto.
Qed.
End QcIM.

Module QaqT.
Import asm.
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
Import Qam0 Qtj QaoQ QapM Q8i QadU QabO Q9E Qas QY Qyl QU QBk QTm Qm5 QZ Qap Qf7 QaE Qm4 QQ QTV Qcf QeX QN Qbh QgS Q8r Qai0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_result_slots(s t:S)ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,List.In i[32;64;192] ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr(Act & Cur & (empty & Emp) & Stack)Low Gap Bank Run Flow.
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros i I;unfold Yj;rewrite(f_equal(@memory _ _)End:memory t=memory z).
fold(Yj z ev i);rewrite(YfQi x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Gap Bk Push Flow i ltac:(cbn in I;lia)).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem YjOt(head u v:state 64 HostMemory.HostMemory)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YkO u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Yj v parent 32=Yj u parent 32 /\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(creation_result_slots c v parent previous o(YP _ _ _ _ Succ Mu)
Fr(proj1 Ic)Low Gap Bc Tail Ok)as Slots.
split;[rewrite Slots by(cbn;tauto);apply Fields;unfold Yzi;cbn;tauto|].
pose proof(Yfb6 u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
unfold spendable,Ybh in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End QaqT.

Module QaqU.
Import asm.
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

Import Qaps QY QoZ Qah QU QTm Qce Qow QuS Qap QaE QJ8 QQ Qac QN QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):Yl t=Yl s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma normal_creation_choice(s t:S)child empty o:
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160=panSem.Word(n2w 0) ->
(forall x u,Yl x=Yl s ->Ya x(strlit "child")child ->
Ya x(strlit "empty")empty ->evaluate(Yyw,x)=(o,u) ->Good u) ->
evaluate(YiG,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YRH=Some(ValWord(n2w 1)))by(unfold YRH;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[YiG YdO]iota beta zeta in(match YiG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YRH Yafy other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(Yafy,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s |+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YaUh,x))as[r v]eqn:Choice;injection Body as <- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(Ykx 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(Ykx 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(Ykx 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(Ym5 _ _ _ _(QU.Ybc x _ _(n2w 160)Cx)E)as Cell.
change(Yj s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as <-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(Yyw,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.

Theorem Ygpv(s t:S)child empty r:
mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160=panSem.Word(n2w 0) ->
YG parent ->YD s parent ->
(forall x u o,Yl x=Yl s ->Ya x(strlit "child")child ->
Ya x(strlit "empty")empty ->evaluate(Yyw,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(YiG,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C Emp R=>Arms x z o E C Emp R F)B F). }
change(evaluate(Seq YiG YiF,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Prefix M)as Mu.

assert(Ev:YD u parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YdGP parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End QaqU.

Module Qaip.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8c QCJ QUt QFK QY QT QU Quv QaoP Qap Qajm Qbg QaE Qoj QQ Qab QOE Qaru QJ Qwe Qag Q1C QN Qbh QgS Qav.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Lemma YgG6 {F} fee op args(s t:state 64 F)ev:
mapped s ->YG ev ->YD s ev ->
evaluate(Y2v(YbZO fee)(Panop op args),s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
destruct(YgBo fee op args s t None Run(or_introl eq_refl))as(amount & A).
pose proof(gas_fee_lookup fee)as Fn;rewrite <-(proj1 M)in Fn.
destruct(YT2 s t _ _ _ _ _ Fn A Run)as(ret & z & Call & ->).
set(en:=unary_entry s(strlit "amount")amount)in *.
change(spendable z ev<=spendable en ev).
assert(Amt:Ya en(strlit "amount")amount)by reflexivity.
destruct fee.
- destruct(Yj en ev 64)as[reg]eqn:R;destruct(Yj en ev 72)as[bank]eqn:B;destruct(Yj en ev 192)as[spill]eqn:S.
exact(YdUn en z ev reg bank spill amount ret(proj1 M)Ev Amt
(YcQ1 en ev M Fr)(conj R(conj B S))Call).
- pose proof(YaGa en z ev amount ret M Fr Ev Amt Call);lia.
Qed.
Theorem YgsJ {F}(s t:state 64 F)child message ret:
YG child ->mapped s ->YD s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s YCF c /\Ya c(strlit "n")n /\w2n n<=65536 /\
Yj s child 128=panSem.Word n /\Ya c(strlit "msg")message /\YD c child /\
spendable c child<=spendable s child /\YQh s c child /\evaluate(YCF,c)=(Some(panSem.Return ret),last) /\
Yx last=Yx t.
Proof.
intros Fr M A Kid Msg Run.
destruct(Ye1u s t child ret Kid Run)as(n & x & u & Length & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YQh s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.QCJ.Move s child s x M Same Dx(Qbg.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YbWS in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbCj(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:YQh s a child)by(exact(ProofBatch0100.QCJ.Move s child x a Mx Read D B Px)).
assert(Aa:YD a child)by(unfold YD;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest a _ _(YlT q eq_refl)Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest b _ _(YlT q eq_refl)Fees')as(c & Bank & Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QCJ.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QCJ.fee_fields s child q eq_refl b None c(YP _ _ _ _ Reg Ma)Pb Bank I)as Pc end.
assert(Visit:reached body s YCF c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylc(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylc(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylc(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylc(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
pose proof(YgG6 false _ _ a b child Ma Fr Aa Reg)as Pay1.
pose proof(YgG6 true _ _ b c child(YP _ _ _ _ Reg Ma)Fr(proj2 Pb)Bank)as Pay2.
assert(Eq:spendable a child=spendable s child).
{ change(spendable z child=spendable s child);unfold spendable,Ybh,Yj.
rewrite(f_equal fst Read:memory z=memory x),(f_equal fst Same:memory x=memory s);reflexivity. }
assert(Pay:spendable c child<=spendable s child)by lia.
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj(proj2 Pc)(conj Pay(conj(proj1 Pc)(conj Install End))))))))).
unfold Ya;rewrite McSlot;exact Msg.
Qed.
End Qaip.

Module QaTP.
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
Import QGw QCJ Qae7 Qaip QakH QasA Qr2 Qtj Q45 Qb9 Qpa QaW2 Qas QY QT QU Qcz QZ Qap Qbg QaE QaD QQ Qab QJ Qac Qag Qaa QaR QN Qbh QgS Qad Qbo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.

 
Theorem YdSR {F}(s en mid:state 64 F)child message hp:
YG child ->mapped en ->YD en child ->Yo en hp ->w2n hp<=w2n Yy ->
returned_deposit s en mid child message ->
exists c x y rv n key,
reached finish_body s(Yh guestFn_set_code)x /\
spendable x child<=spendable en child /\mapped c /\mapped x /\YQh en c child /\
Yj en child 128=panSem.Word n /\w2n n<=65536 /\
Ya x(strlit "code")hp /\Ya x(strlit "code_len")n /\Ya x(strlit "addr")key /\
Yj x message 32=panSem.Word key /\
w2n hp+w2n n<=w2n Yy /\
table_heap_frame c x hp(Yaa hp(n+n2w 8)%w) /\
globals x=globals c |+ (strlit "heap_ptr",ValWord(Yaa hp(n+n2w 8)%w)) /\
(forall a,scratchStart<=w2n a ->memory x a=memory c a) /\
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
Yx mid=Yx y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros Fr M A H Cap(_ & d & done & ret & At & Ch & Ms & Pre & Run & End).
assert(Md:mapped d)by(change(mapped(Yl d));rewrite Pre;exact M).
assert(Ad:YD d child)by(change(YD(Yl d)child);rewrite Pre;exact A).
destruct(YgsJ d done child message ret Fr Md Ad Ch Ms Run)
as(n & c & last & Visit & Narg & Small & Size & Msg & Active & Pay & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:YQh en c child)by(change(YQh(Yl d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 C);exact H).
destruct(YaON c last hp n ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Heap & Globals & Body & Close & (m & key & LocalMsg & Addr & Cell) & High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(Yn _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
assert(Deb:spendable x child<=spendable en child).
{ change(spendable c child<=spendable(Yl d)child)in Pay;rewrite Pre in Pay.
assert(Same:spendable x child=spendable c child).
{ destruct Fr as(Lo & Roof & _);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybh,Yj;rewrite !High by(change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
now rewrite Same. }
split;[exact(Yn _ _ _ _ _ _ At Enter)|split;[exact Deb|]].
refine((conj Mc(conj(path_mapped _ _ _ _ Md Enter)
(conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(Yj(Yl d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
rewrite(f_equal(@Yx _)End:Yx mid=Yx done),<-Back,
(f_equal(@Yx _)Close:Yx last=Yx y).
split;[reflexivity|split].
+ rewrite(f_equal(@memaddrs _ _)End:memaddrs mid=memaddrs done),D,
<-(f_equal(@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+ rewrite(f_equal(@be _ _)End:be mid=be done),B,
<-(f_equal(@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem YiqZ(s en mid:state 64 F)child message:
mapped en ->YD en child ->YG child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s(Yh guestFn_set_code)x /\
spendable x child<=spendable en child /\table_heap_frame en x hp(Yaa hp(len+n2w 8)%w) /\mapped x /\G x /\Live x /\YD x child /\
Yo x(Yaa hp(len+n2w 8)%w) /\
Ya x(strlit "code")hp /\Ya x(strlit "code_len")len /\Ya x(strlit "addr")key /\
Yj x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n Yy /\
Yb1 en x bs tx msg fence first /\Yfe en x tx msg /\Yqj en x bs tx msg /\
YaDA en x child /\Yj x child 160=panSem.Word(n2w 0) /\
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
Yx mid=Yx y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(YdSR s en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Pay & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(YdWJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g |+ (strlit "heap_ptr",ValWord(Yaa hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx & Lx).
destruct(YaWg en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(Ypw en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P & C & R).
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Pay|split;[exact Step|]]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End QaTP.

Module Qdxw.
Import Qcs Qdj.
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
Import QbwS QhC QaTP Qae7 Qr2 Qtj QeD Q6g Qa9K Qc0R Qa4q Qcja QY QT Qcz Qan QZ Qap QaD QQ Qa6 Qai QJ Qaa QN QG Qbh QgS QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiqL input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->YAu en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
spendable mid child<=spendable en child.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(YiqZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Pay & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:Ycv bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:Yj x message 32=Yj en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yj;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YJ6 _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(Yb2 en x bs tx msg fence first addr Res K)]. }
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(Yc9h start x y rv Map Base(Yn _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:YAu x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(YaJW en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Y6o en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
pose proof(Yg5a input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
Yc3 Yc2 YF rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(Effect & Wxy).
pose proof Effect as(Gy & Ly & _).
pose proof(YaAm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)
y mid(YP _ _ _ _ Body Mx)Gy Ly Back Dom Byte)as End.
destruct(YaD9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)
as(Gm & Lm & Prot & Pr & Ca & Rep).
pose proof(Yayq x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W & K & Dt & Grow).
assert(Same:spendable mid child=spendable x child).
{ unfold spendable,Ybh,Yj.
destruct Fr as(_ & Roof & _);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite !W by(rewrite Yq by lia;lia);reflexivity. }
now rewrite Same.
Qed.
End Qdxw.

Module QcjR.
Import Qcs Qdj.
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
Import HostMemory.
Import asm.
Import extra.
Import Qpf QGw Qa4p QcaQ Qdxw Qae7 Q2r Qr2 Qtj Qada Qafz QeD Q6g Qb9 Qpa QabQ Qa27 QTz Qa9K Q9Y QaAp Qas QY QT QU Qjq Qcz Qow Qan QZ QaE QaD QQ QOg Qa6 Qab Qai QJ Qac QaS QbA Qaa QN QG QgS QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YcZe input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
YtW s child rec ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
exists mid u last,spendable mid child<=spendable s child /\(exists sn,reached finish_body s Yco sn /\Yl sn=Yl s /\
Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child /\Ya sn(strlit "msg")message /\
evaluate(Yco,sn)=(None,mid) /\returned_deposit s sn mid child message) /\
YDA s mid bs tx msg fence first /\
memaddrs mid=memaddrs s /\(forall low,YaG low(globals s) ->YaG low(globals mid)) /\
G mid /\Live mid /\YAu mid child rec bs tx msg /\Yj mid child 160=panSem.Word(n2w 0) /\
mapped mid /\Yfe s mid tx msg /\Yqj s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory s a) /\
(forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s YdO u /\
Ya u(strlit "child")child /\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message /\
Yl u=Yl(Ye2 mid parent prev) /\
evaluate(YdO,u)=(Some result,last) /\Yl last=Yl z /\
Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\
YHj s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
(en & mid & Site & Frame & Kind & Ch & Ms & Pre & Le & Ge & Ret & Next).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(YPm s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YAu s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(Yayq s en child rec bs tx msg Fc(YKg s en(Ymc s en Frame))
(Yx8 s en bs tx msg Frame)Child)as Ce.
assert(Loce:Ycx bs tx msg fence first en child)by exact(YfS bs tx msg fence first s en child Frame Loc).
pose proof(YiqL input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as Pay.
destruct(Ydrs input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(High a H(YJ6 child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yj mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold Yj;apply Hi;rewrite Yq by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists mid,u,last.
split;[change(spendable mid child<=spendable(Yl s)child);rewrite <-Frame;exact Pay|].
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(Ya9s s en mid bs tx msg fence first(Ya1 _ _ _ _ _ _ _ Frame)_ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal(@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj(YP _ _ _ _ Pre Me)
(conj(Ygn s en mid tx msg(Ygl s en tx msg Frame)Records)
(conj(YyU s en mid bs tx msg(Yx8 s en bs tx msg Frame)Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite Yq by lia;lia.
- refine(YeA s en u _ _ _ _ _(Ya1 _ _ _ _ _ _ _ Frame)_).
refine(YeA en mid u _ _ _ _ _ Pres _).
exact(YeA _ _ _ _ _ _ _ _(proj1(YayS mid parent prev bs tx msg fence first))
(Ya1 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yj;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(Yx8 s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yj;rewrite Mu0;apply Hi;rewrite Yq by lia;lia.
Qed.
End QcjR.

Module QcIN.
Import Qcs Qdj.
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
Import HostMemory.
Import asm.
Import extra.
Import Qpf QaqT QbOT Qa4p Qr2 QaqU Qcul QcjR Qtj Qada Qafz QeD Q6g QGm QabQ Q8i QadU QTz QbM Qas QY QT Qcz Qan QZ QaE Qm4 QaD QQ QKc QOg Qa6 Qai QJ Qac QaS Qni QaR QN QdO QG Qbh QgS QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjOR input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
YtW s child rec ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YHj s z parent prev bs tx msg fence first /\
Yj z parent 32=Yj s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
split.
{ exact(proj1(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow)). }
destruct(YcZe input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(YJ6 child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U : globals u=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
set(Credit:=fun y:state 64 HostMemory.HostMemory=>Yj y parent 32=Yj s parent 32 /\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yl z));rewrite <-End;change(Credit last).
refine(Ygpv parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybh;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YkO x parent prev).
{ apply(Yyu s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yae true::Yie) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YuC;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YahC s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaG low(globals s) ->YaG low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ybdm s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX
(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(Yad8 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own & Fl).
destruct(YjOt head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as(Len & Pay).
unfold Credit;split.
- rewrite Len;unfold Yj;rewrite MemX;apply Slot;lia.
- assert(EqParent:spendable x parent=spendable s parent).
{ unfold spendable,Ybh;rewrite <-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yj;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybh,Yj;now rewrite MemX).
lia.
Qed.
End QcIN.

Module QcIO.
Import Qcs Qdj.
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
Import HostMemory.
Import asm.
Import extra.
Import QGw Qa4p Qr2 QcIN Qtj Qada QeD Qb9 Qpa QabQ Q8i QTz QdA QY QT Qcz Qan QZ QaE QaD QQ Qa6 Qai QJ QN QG QgS QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjO9 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
YbL start before ->YjD before s ->Yfe before s tx msg ->Yb1 before s bs tx msg fence first ->
Ycx bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YHj s z parent prev bs tx msg fence first /\
Yj z parent 32=Yj s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold YD in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo & Hi & _);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:Ycx bs tx msg fence first s child).
{ refine(YaQM bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YjOR input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End QcIO.

Module QcjS.
Import Qcs Qdj.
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
Import HostMemory.
Import asm.
Import extra.
Import QGw Qa4p QaG2 QcIL Qr2 QcIM QbO7 QcIO Qtj Qada QeD Qb9 Qpa QabQ Q8i QTz QdA QY QT Qcz Qan QaD QQ Qa6 Qai QJ QN QG QgS QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yk5k input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
YbL start before ->YjD before s ->Yfe before s tx msg ->Yb1 before s bs tx msg fence first ->
(kind=n2w 2 ->Ycx bs tx msg fence first before child /\Yj before child 112=panSem.Word message) ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev kind message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(finish_body,s)=(Some result,z) ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YHj s z parent prev bs tx msg fence first /\
Yj z parent 32=Yj s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ exact(YjGB head before s z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent prev kind message rest result Return Other Room M Pl Bo Gs Parked Flow Run). }
destruct(classic(YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(YjO9 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(YaVa start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(YiIH before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(YcYc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End QcjS.

Module Qb3X.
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
Import Qku Qa4p QalQ QasL Qr2 Quj Qazo Qpx Qbro Qtj QaXU Qada Qb9 Qpa Qave Q8i QTz Qbwn QdA Qas Qcj QY QiR Qoc QZ Qa1 QaN QaD Qpb QQ Qab QJ Qac QxF QaR QN Qbh QuE Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).

Theorem YbY3(start head pre x ep en:S)cell dir floor packet stop child0 rec0 p0 prev0 k0 msg0 tail:
mapped(dec_clock pre) ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre) ->
YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
YbL start pre ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->
(forall rec p,YwV pre rec p ->Ybic pre bs tx msg fence first p rec) ->
reached YU(dec_clock pre)Ybv x ->Yl x=Yl pre ->
evaluate(epilogue_call,x)=(None,ep) ->Yl en=Yl ep ->
eval ep Yky=Some(ValWord(n2w 0)) ->
Yq9 pre en child0 rec0 p0 prev0 k0 msg0 tail ->
YkO en p0 prev0 /\YBl bs pl rows n bo arr tx log buf msg fence first en /\
Yb1 pre en bs tx msg fence first /\
YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Old Site X Epi Same Test HeadParent.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre)x X Gp)as Gx.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(YaH _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi M)).
pose proof(Yn3 x ep en High(Ymc ep en Same))as Hentry.
pose proof(Ytk start pre x X Cut Buffer)as Bank.
pose proof HeadParent as(Chain & Link0 & _ & Fc & _ & _ & Above & Fp & Gap & Child & Cont & EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(Ybcz start pre child0 rec0 p0 prev0 tail
(proj1(proj1(proj1 Sep)))Chain)as Bk.
destruct(proj1(Ya99 pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
assert(Slot:forall i,i<=232 ->Yj en p0 i=Yj pre p0 i).
{ intros i Small;unfold Yj;rewrite(proj1 Hentry).
- now rewrite(f_equal(@memory _ _)X:memory x=memory pre).
- destruct Fp as(LowP & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yh3,Ybh;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as <-.
rewrite Slot,K in Ac by lia;injection Ac as <-;exact Side. }
assert(Reservations0:Yb1 pre en bs tx msg fence first).
{ exact(YeA _ x _ _ _ _ _ _(Ya1 _ _ _ _ _ _ _ X)
(YeA x ep en _ _ _ _ _ Pres(Ya1 _ _ _ _ _ _ _ Same))). }
split.
2:{ split;[exact Reservations0|exact(YfT7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same)]. }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _((p0,prev0)::tail)
(conj Chain(or_introl eq_refl))))))as Ready.
destruct(YyZ start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:YdLd bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal(@memory _ _)X:memory x=memory pre)as Mem.
rewrite(f_equal(@globals _ _)X:globals x=globals pre),Cur0 in Rc;injection Rc as <-.
pose proof(proj1 Link)as P;rewrite Mem,(proj1 Link0)in P;injection P as <-.
destruct Ready as(L & O & R).
split;[exact(Ym7 _ _ _ _ Mem L)|split;[now rewrite Mem|]].
split;[exact(Ysf _ _ _ _ _ _ _ _ X R)|].
intros b len Seg;left;exact(packet_journal x p0 bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)
msg fence first(w2n packet+96)b len(All child rec0 _ Current p0 prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(YyU x ep en bs tx msg Replay(Yx8 ep en bs tx msg Same))as Ext.
pose proof(Ypw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(YeA x ep en bs tx msg fence first Pres(Ya1 ep en bs tx msg fence first Same))as Reservations.
pose proof(YbAz x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Ybh4 bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(YbHx x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
exact(YeP7 bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen)))ReservedWords(Yaba x ep en log Same Pass)Seed Saved).
Qed.
End Pop.
End Qb3X.

Module QbYu.
Import Qcs Qdj.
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
Import HostMemory.
Import asm.
Import extra.
Import QGw QaKh QbpP QaW0 QbwU QcjS Qb3X Qr2 Qtj Q4v Qpa QT Qan Qa1 QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YbGM input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->
Yek bs tx msg fence first pre ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp(Sep & Bank & Joint)Ready
mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
destruct(YbY3 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
refine(Yk5k input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow).
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End QbYu.

Module QcIP.
Import Qlj.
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

Import QoW QbpP Qqx QbG2 QbYu QaSD Qr2 Q1H QiF QhR Qtj Q4v QdA Qas QT Qau Qan QaK Qdi Qa1 Qbj Qca Qak Qc6 QaD QbE Qa5 QQ QaQ Qa6 Qcy Qai QaH QcO QJ Qaa QN Qkf QG Qay QdZ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Definition YlSW cut:Prop:=
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut+1 ->
YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
~YtJ(dec_clock x)b ->~Ytl(dec_clock x)b ->List.In(w2n b)YdCN ->
YAz y base /\YDJ x y credit).

Definition Yhsl(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yq7 head cut ->
YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->YlSW prev) /\
Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
YbZK bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).

Theorem Yhsm(Extra:S->Prop)lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall x,Extra x ->G x /\Yek bs tx msg fence first x /\
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->
Yhsl Extra lower ->YfDJ start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Extra lower.
Proof.
intros D Equal main M Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble Order Fit Low Addr Pl Bo Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers & Rest);split;[|exact Rest].
intros prev Eq Bound;split;[|exact(Writers prev Eq Bound)].
intros x y j Pr On Run Again TimeY Meter Clean.
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
pose proof(Earlier x Pr On Above)as Boundary.
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx & Read & (_ & Active) & _).
assert(L:Live x).
{ destruct Boundary as(_ & (ev & rec & tail & root & stack & ((E & _) & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
rewrite Equal in M,Sys,Unp,P,Nibble,Boundary.
exact(YbGM input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M(Qau.Yad guestAst _ s0 D)Sys Iter Unp P Time PL Before After Output Array Floor Sponge Nibble(YjS input ctxt s0 k sys driver head D Sys Path)Order Fit Low Addr Pl Bo Gx L Boundary Read).
Qed.
End Cleanup.
End QcIP.

Module QbYv.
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

Import QjY QoW QbpP Qqx QbG2 Qc12 Q5F QaSD QauF Qr2 QaIM Q1H QiF QhR Qtj Q4v Qvg Q8y QcIP QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QaD Qpb QbE Qa5 QQ QaQ Qa6 Qcy Qab Qai QaH QcO QJ Qaa QN Qkf QG Qay Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Definition YjpJ cut:Prop:=
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut+1 ->
YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
~YtJ(dec_clock x)b ->~Ytl(dec_clock x)b ->List.In(w2n b)[240;241;242;244;245;250] ->
YAz y base /\YDJ x y credit).

Definition YggB(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yq7 head cut ->
YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->YjpJ prev) /\
Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
YbZK bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).

Theorem YggC(Extra:S->Prop)lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Yah bs tx ->
(forall x,Extra x ->G x /\Yek bs tx msg fence first x /\
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) ->
YggB Extra lower ->
Yhsl start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers & Rest);split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(N.eq_dec(w2n b)255)as[Kind|Other].
2:{ refine(Writers prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS _).
unfold YdCN in Bytes;cbn[List.In]in Bytes|-*;intuition congruence. }
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as((((_ & X) & CR) & _) & _ & Joint).
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx & Read & Old & kb & Layout).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
refine(Yeom start x y base credit j pc b M(Yn _ _ _ _ _ _ Sys Visit)On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)x eq_refl Joint)as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(E' & R' & _).
change(YD x child)in E';change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r))in R'.
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Bal:Yb6 en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en).
{ apply(YfT en x en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Frame).
refine(conj Nest(conj(conj Xs(conj(CR ev rec tail Cs)_))(conj(conj(proj1(proj1 Xs))L)Ix))).
intros p _;now rewrite(f_equal(@memory 64 _)Frame:memory en=memory x). }
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x en Frame Old)as Good.
destruct(YmY bs tx msg fence first x en Frame Read)as(Loc & Marks & _).
pose proof(proj1(proj1(proj1(proj1(proj1(proj2 Bal))))))as Act.
unfold w2w in Fe;rewrite Kind in Fe.
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
rewrite Equal in Sys,U,P.
exact(YfPb input ctxt s0 k main sys en u start address(w2n packet+96)kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P Ms(Yn _ _ _ _ _ _ Iter Inside)Fe Bal(Loc ev Act)Order ltac:(lia)Time
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
(Y56 msg tx x en(f_equal(@memory 64 _)Frame) (proj1(proj2 Gx)))Marks(proj1(proj1 Good)ev Act)Call).
Qed.
End Cleanup.
End QbYv.

Module Qc13.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWp QT Qkb Qfq Qb8 Qan Qaj QyH QQ Qa6 Qgf Qab Qai Qao QJ QkZ Qaa QN QbCZ QG Qam.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YglA input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(Ycz x ev rec St)as Low.

intros a Bound.
exact(YaYD input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Qc13.

Module Qb3Y.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu QaM Qbtc QJ Qac QN.
Open Scope N_scope.

 
Section Relation.
Context {F:Type} (rel:state 64 F->state 64 F->Prop).
Definition YaXV(s t:state 64 F):=rel(Yl s)(Yl t).
Hypothesis path_refl:forall s,YaXV s s.
Hypothesis path_trans:forall s u t,YaXV s u->YaXV u t->YaXV s t.
Definition Yc5d root(start:state 64 F)f:=forall s args p ls rt t v,
entry_call s f args p ls rt -> reached root start p(set_locals ls(dec_clock s)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->YaXV s t.
Local Opaque evaluate Yi.
Lemma Ylpm root(start:state 64 F)allow
(env:forall f,allow f=true ->Yc5d root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->YaXV s t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;apply path_refl.
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
eapply path_trans;[eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run]|
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E]].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
eapply(env m H s l body ls rt u _ Enter);[eapply reached_child;[exact R|eapply called_run;exact Enter]|exact Run].
Qed.

Lemma YdMW root(start:state 64 F)allow
(env:forall f,allow f=true ->Yc5d root start f)mark target u p s:
caller_path mark target u p s -> prefix_gas mark allow p=true ->reached root start(before_mark mark p)s ->YaXV s u.
Proof.
induction 1;intros Checked R;[apply path_refl| | |].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
eapply path_trans;[eapply Ylpm;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0]|
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
pose proof(env _ A _ _ _ _ _ _ _ H0(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ H0))H1)as Step.
assert(Rest:YaXV(set_var k v(set_locals(locals s)mid))u)by
(eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]]).
exact(path_trans s mid u Step Rest).
Qed.

End Relation.
End Qb3Y.

Module Qc14.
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
Import Qnr Qn9 QU Qqs Qv6 Qap Qak Qid QaH QJ Qac QN QaX Qay Qj3 Ql4 Qav.
Open Scope N_scope.
Theorem YkFq {F}(s t:state 64 F)ev empty flag gas:
Ya s(strlit "gas")gas ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\exists u last,Ya u(strlit "gas")gas /\reached Ybm s YOy u /\
evaluate(YOy,u)=(Some(panSem.Return flag),last) /\Yl t=Yl last /\globals u=globals s /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run Nonone.
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in Run;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydl _ _ _ _ _(YlT YDS eq_refl)Next)as(y & Clear & Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 x y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last & V & Tail & End2).
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YTe(snd Yw8),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YTe,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(YeEp _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(YcOb _ _ _ Guard)|].
unfold YTe in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst Yw8)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Loc:locals y=locals x).
{ destruct(YaQ YI YDS x)as(k & W).
destruct(YBG x y _ _ k Clear W)as(vs & p & ls & sh & rv & post & j & Args & Lookup & Call & _ & -> & _).
reflexivity. }
exists u,last;split.
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst Yw8))YOy panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qc14.

Module QcuN.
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
Import asm.
Import Qnr Qd6 QaB QapL Qc14 QY QU Qqs Qv6 Qjf Qb8 Qap QaJ Qak QaE QWz Qaim Qa0 QpV QQ Qqk Qab QaH QahI Qcf QJ Qac QN Qay Qbh QgS Qj3 Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YeZi {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(YHU,s)=(Some(panSem.Return rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return rv),t))in Run.
destruct(YaB(discard "stack_push" args)_ _ _ _ eq_refl Run)as(u & Push & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _ <-.
destruct(YaQ YI(discard "stack_push" args)s)as(k & W).
destruct(YBG s _ _ _ k Push W)as(vs & p & ls & sh & value & z & j & Args & Lookup & Body & _ & -> & _).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
exact(YeUB(set_locals ls(dec_clock s))z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.

Lemma YkFj {F}(s t:state 64 F)ev rec rv gas:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ya s(strlit "gas")gas ->evaluate(YOy,s)=(Some(panSem.Return rv),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:Ydo s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(YaB Yo2 _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(Yagp s u s ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yagp u v s ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yb2A v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(YeZi w t ev rec rv(YP _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(YcL1 v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(YaYZ _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(YaYZ _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Ev;rewrite Ev in Act;injection Act as <-.
rewrite(proj2(Ybi _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as <-.
unfold spendable,Ybh,Yj in *.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite Total,Reg;pose proof(YaE0 reg gas);lia.
Qed.

Theorem YgRD {F}(s t:state 64 F)ev rec flag gas:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ya s(strlit "gas")gas ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Sx Gas Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(YkFq s t ev empty flag gas Gas(proj1 M)Ev Empty Run Reject)as(_ & u & last & Amount & At & Branch & End & Gl & Mem).
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
change(spendable(Yl t)ev<=spendable s ev+w2n gas);rewrite End.
refine(N.le_trans _ _ _(YkFj u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybh;rewrite !Keep by auto;lia.
Qed.
End QcuN.

Module Qba3.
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
Import asm.
Import Qd6 QaB QasW QbSR QcuN QHj QeL QFK QY QT QU Qqs Qv6 Qgw Qjf Qb8 Qga QcK Qap QaJ Qak QaE QCD QWz Qaim Qbr QpV QQ QEi Qer Qqk Qab Qbq Qao QJ Qbv Qac Qag Qae0 Qamt QN QgS Qj3 Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YdIN {F}(s t:state 64 F)ev:
mapped s ->YG ev ->YD s ev ->
evaluate(Yo2,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
unfold Yj;apply Other;intro E;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma YkFl {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(YOy,s)=(Some(panSem.Return rv),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:Ydo s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(YaB Yo2 _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(Yagp s u s ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yagp u v s ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yb2A v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(YaJj YHU w t ev rec 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push Logic.I).
rewrite(YdIN v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(YaYZ _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(YaYZ _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Ev;rewrite Ev in Act;injection Act as <-.
rewrite(proj2(Ybi _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold Yj;rewrite Other,Keep by(intro E;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.

Theorem YkFu {F}(a s t:state 64 F)ev rec flag gas:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ya s(strlit "gas")gas ->YdV a s ev rec ->Ydp s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
YlF a t ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject.
destruct(YaJ3 s t ev rec flag M Fr Gap Sx Run Reject)as(_ & ((Et & Rt & _) & _) & Keep).
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split.
- apply(Yrs s t ev Len).
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(Yb8H s t ev empty flag(proj1 M)Ev Empty Run Reject)as(_ & u & last & At & Branch & End & Gl & Mem).
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yj u ev 32).
+ exact(YkFl u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+ apply Mem;intros i I E;cbn[List.In]in I;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia.
- left;exact(conj Et(conj Rt(N.le_trans _ _ _(YgRD s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget))).
Qed.

Lemma Yfad {F}(s t o:state 64 F)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ydo o s ev rec ->evaluate(QCD.after_started,s)=(r,t) ->YaU r ->Ydo o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>Ydo o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(YqN o x y ev rec E B)).
assert(Calls:forall site f args,YcE f=true ->YJ site f args ->YcC QCD.after_started s Q site f args)
by(intros site f args Se Here;exact(YjI QCD.after_started s o ev rec site f args M Fr Gap Se Here)).
exact(YtX QCD.after_started s Q Transfer _(Yoq QCD.after_started s Q Transfer YcE Calls M 1)M QCD.after_started started_tail_checked s r t(reached_root _ _)Qs Run Flow).
Qed.

Theorem YgRG {F}(a s t post fin y:state 64 F)ev rec flag gas value:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ya s(strlit "gas")gas ->YdV a s ev rec ->Ydp s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
Yl post=Yl t ->mapped post ->
evaluate(QCD.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->YlF a y ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject Fp Mp Tail Fy.
destruct(YkFu a s t ev rec flag gas M Fr Gap Sx Gas Obs Len Budget Run Reject)as(Watch & Al & _).
pose proof(proj1(proj2(YaJ3 s t ev rec flag M Fr Gap Sx Run Reject)))as St.
assert(B:Ydo a post ev rec)by(change(Ydo a(Yl post)ev rec);rewrite Fp;exact(conj St Watch)).
destruct(Yfad post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E & R & _) & _) & W).
change(YlF a(Yl y)ev rec);rewrite Fy.
split;[exact W|split].
- refine(Yrs post fin ev _(YaJj _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap(proj1 B)Tail Logic.I)).
change(Ydp(Yl post)ev);rewrite Fp;exact Al.
- left;refine(conj E(conj R _)).
assert(Static:Yd9(effect_function Yyp 1)QCD.after_started=true)by reflexivity.
pose proof(proj2(YbuX _ _ _ ev rec _ _ Static Mp Fr(proj1(proj1 B))Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
change(spendable(Yl post)ev<=spendable a ev);rewrite Fp.
exact(N.le_trans _ _ _(YgRD s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget).
Qed.
End Qba3.

Module QaHB.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QasW Qba3 Qci QdP QG2 QjN QT QU Qgw Qb8 Qga Qap QTA Qgx QCD QaM QQ QjR Qat Qab QaH QoB QJ Qac Qag QkZ Qa8 QN QgS Qj3.
Open Scope N_scope.
Import ListNotations.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.

Definition YGp:exp 64:=RField 1(Var Local(strlit "mcg")).

Lemma YcnW {F}(s:state 64 F)args vs p ls rt:
List.nth_error args 0=Some YGp ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists gas,eval s YGp=Some(ValWord gas) /\FLOOKUP ls(strlit "gas")=Some(ValWord gas).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold YbHr in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v0 as[[gas]| |];try discriminate ty0.
destruct(QdP.mmap_nth _ _ _ _ _ Eval First)as(rv & [= <-] & Arg).
exists gas;split;[exact Arg|reflexivity].
Qed.

Theorem YknX {F} op(a h t:state 64 F)ev rec ret:
let p:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
(forall site pre gas,
caller_path Yhe(Y2l p)site p h ->
evaluate(YdN p,h)=(None,pre) ->Yx pre=Yx site ->
eval site YGp=Some(ValWord gas) ->
Yaw site ev rec /\YdV a site ev rec /\Ydp site ev /\
spendable site ev+w2n gas+2<=spendable a ev) ->
(forall en mid gas,reached p h Ybm en ->YlW en ->
Ya en(strlit "gas")gas ->Yaw en ev rec ->YdV a en ev rec ->
Ydp en ev ->spendable en ev+w2n gas+2<=spendable a ev ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
YlF a mid ev rec) ->
YlF a t ev rec.
Proof.
intros p Kind M Fr Gap Run Prefix Launched.
assert(Actual:fst(Yj9 p)=fst(Yj9(YnY op)))by(unfold p;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 p))QCD.after_started))by(unfold p;destruct Kind as[->| ->];reflexivity).
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root p h)Run)as(site & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:YlW(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(YlG _ _ _ _ Site)).
rewrite Actual in Args;pose proof(Yam9 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a0 & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
assert(First:List.nth_error(fst(Yj9 p))0=Some YGp)by(unfold p;destruct Kind as[->| ->];reflexivity).
rewrite(YlG _ _ _ _ Site),(proj1 M)in Look.
destruct(YcnW site _ _ _ _ _ First Args Look)as(gas & Arg & Gas).
assert(Path0:caller_path Yhe(Y2l p)site p h).
{ unfold Y2l,Yj9;rewrite Cut;exact Path. }
destruct(Prefix site pre gas Path0 Exec Data Arg)as(Live & Obs & Len & Pay).
set(en:=set_locals ls(dec_clock site))in *.
assert(Stack:Yaw en ev rec)by exact(Yei site en ev rec eq_refl Live).
destruct(classical_dec(flag=ValWord(n2w 1)))as[->|Reject].
- assert(Same:fin=empty_locals post)by(apply(started_skip _ _ ret);[unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]).
change(YlF a(Yl t)ev rec);rewrite End,Same.
exact(Launched en mid gas R Q Gas Stack Obs Len Pay Body).
- exact(YgRG a en mid post fin t ev rec flag gas ret(path_mapped _ _ _ _ M R)Fr Gap Stack Gas Obs Len
(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body Reject eq_refl Mp Tail End).
Qed.
End QaHB.

Module QM7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qbz.
Import Qat Qad QalD QPQ QAG QaJb Qdb Qao Qadi QaGr QaU Qbk Ql7 QaF4 QAc QOi Qa8 QjH QbH Qbd Qaa.
Import extra.
Example ordinal_transaction_origin:
forallb(cut_entry YuM YNC(fun _=>true))(functions guestAst)=true /\
Ye0 YuM YNC(fun _=>true)QG.entry_call=true /\
Ye0 YuM YNC(fun _=>true)Ydd=false /\
YeS YuM QG.entry_call=[Yar].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ykzi {F} high(start callsite ret u:state 64 F)out:
mapped start ->code ret=Yi ->reached QG.entry_call start Ydd callsite ->
reached YbZ(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(YOx high)(YTE high))u ->
exists pub a arr n j,
reached QG.entry_call start YiN a /\child_run Yth pub YiN a /\reached YiN a Ydd callsite /\
Ya a(strlit "rcs")arr /\Yo a(Yaa arr(YFE n)) /\
(w2n arr<=w2n Yy ->w2n arr+w2n(YFE n)<=w2n(Yaa arr(YFE n))<=w2n Yy) /\
reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")n /\Yo pub arr /\
(w2n arr<=w2n Yy ->w2n arr+w2n(YFE n)<=w2n Yy) /\
Ya u(strlit "index")(n2w j) /\j<=YaSh /\j<w2n n.
Proof.
intros M Cr Call At;destruct ordinal_transaction_origin as(Closed & Root & Bad & Only).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Call)as(p & en & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)Seen Mark)as In;rewrite Only in In;destruct In as[<-|[]].
destruct receipt_index_checks as(Ex & Check & Slot & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
pose proof(YbsG _ _ _ _ _ _ Way Slot)as Name.
pose proof(Yc3Q high(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))u Cr At)as Name2.
cbn[set_var set_locals locals]in Name2;rewrite FLOOKUP_UPDATE in Name2.
destruct(YJp start en M Seen)as(init & head & j & ls & rv & last & Visit & Through & Past & On & Id & Cap & _).
destruct(YdoN start init M Visit)as(pub & P & Steps & Same).
pose proof Steps as View;cbn[YdNX spine_route Yth]in View.
destruct View as(q & a & [= <-] & Edge & Tail).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[YaGj]YiN)pub YiN a)in Edge.
assert(Cp:=proj1(path_mapped _ _ _ _ M P)).
destruct(YoS _ _ _ _ _ _ _ _ pub a(proj1 array_loop_path)Cp Edge)
as(body & ls0 & rt & val & z & (vs & A & L & _) & Run & Caller).
destruct(YaUe _ _ A)as(n & Ntx & ->).
unfold lookup_code in L;rewrite Cp,Yet in L;destruct(_ && _)%bool in L;
[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdK st z(YFE n)val Cp eq_refl Run)as(arr & Ptr & Bound & Top & Val & _ & G)end.
assert(Route:reached YiN a Ydd callsite).
{ eapply Yn;[exact(Yd3 _ _ _ _ _ Tail)|eapply Yn;[exact Through|exact Path]]. }
exists pub,a,arr,n,(N.of_nat j);split;[eapply reached_child;eassumption|split;[exact Edge|split;[exact Route|]]].
split;[rewrite Caller,Val;apply YaS|split;[rewrite Caller;unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity|split;[auto|]]].
split;[exact P|split;[exact Ntx|split;[exact Ptr|split;[intros H;specialize(Bound H);lia|split;[unfold Ya;rewrite Name2,Name;exact Id|split;[exact Cap|]]]]]].
apply(YceQ start init head j n M Visit Past);[unfold Ya;rewrite Same;exact Ntx|exact On].
Qed.
Theorem Ykzh {F} high(start callsite ret u:state 64 F)out:
mapped start ->code ret=Yi ->reached QG.entry_call start Ydd callsite ->
reached YbZ(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(YOx high)(YTE high))u ->
exists pub arr n j,reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")n /\Yo pub arr /\
(w2n arr<=w2n Yy ->w2n arr+w2n(YFE n)<=w2n Yy) /\
Ya u(strlit "index")(n2w j) /\j<=YaSh /\j<w2n n.
Proof.
intros M Cr Call At;destruct(Ykzi high start callsite ret u out M Cr Call At)
as(pub & a & arr & n & j & _ & _ & _ & _ & _ & _ & Fields).
exists pub,arr,n,j;exact Fields.
Qed.
Theorem YgOO {F} high(start callsite ret u:state 64 F)out:
mapped start ->code ret=Yi ->reached QG.entry_call start Ydd callsite ->
reached YbZ(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(YOx high)(YTE high))u ->
exists pub n j,reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")n /\
Ya u(strlit "index")(n2w j) /\j<=YaSh /\j<w2n n.
Proof.
intros M Cr Call At;destruct(Ykzh high start callsite ret u out M Cr Call At)
as(pub & arr & n & j & P & Ntx & _ & _ & Id & Cap & Count).
exists pub,n,j;auto 8.
Qed.
End QM7.

Module QaaC.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.

Open Scope N_scope.

 
Lemma YfzF {F}(m1 m2:prog 64->bool)(target:prog 64)(u:state 64 F)(p:prog 64)(s:state 64 F):
caller_path m1 target u p s ->m2 target=true ->
(forall q,List.In q(Qcr.subs p) ->m2 q=true ->m1 q=true) ->caller_path m2 target u p s.
Proof.
induction 1 as[Mk|k sh e b s v Mf Ev Sh R IH|a b s mid Mf Ev R IH|k sh f args q s pc ls rt v mid Mf En Ev S1 S2 R IH];intros M2 C.
- apply at_mark;exact M2.
- assert(N:m2(Dec k sh e b)=false).
{ destruct(m2(Dec k sh e b))eqn:E;[rewrite(C _(Qcr.YblB _)E)in Mf;discriminate|reflexivity]. }
eapply after_dec;[exact N|exact Ev|exact Sh|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qcr.subs];right;exact I].
- assert(N:m2(Seq a b)=false).
{ destruct(m2(Seq a b))eqn:E;[rewrite(C _(Qcr.YblB _)E)in Mf;discriminate|reflexivity]. }
eapply after_seq;[exact N|exact Ev|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qcr.subs];right;apply in_app_iff;right;exact I].
- assert(N:m2(DecCall k sh f args q)=false).
{ destruct(m2(DecCall k sh f args q))eqn:E;[rewrite(C _(Qcr.YblB _)E)in Mf;discriminate|reflexivity]. }
eapply after_bind;[exact N|exact En|exact Ev|exact S1|exact S2|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qcr.subs];right;exact I].
Qed.

Lemma Y0Q {F}(m:prog 64->bool)(target:prog 64)(u:state 64 F)(a b:prog 64)(s:state 64 F):
caller_path m target u(Seq a b)s ->m(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path m target u b mid.
Proof.
intros C Mf;remember(Seq a b)as p0 eqn:Ep.
destruct C as[Mk|k sh e b0 s0 v Mf0 Ev Sh R|a0 b0 s0 mid Mf0 Ev R|k sh f args q s0 pc ls rt v mid Mf0 En Ev S1 S2 R];try discriminate Ep.
- congruence.
- injection Ep as -> ->;exists mid;exact(conj Ev R).
Qed.

Lemma Ya02:Yar=Seq Qc1.fresh_tx_call(YdF false).
Proof. vm_compute;reflexivity. Qed.
Lemma YgY8:YNC(Seq Qc1.fresh_tx_call(YdF false))=false.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfu7:Yov Ydd=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkMk:List.forallb(fun q=>negb(Yov q)||YNC q)(Qcr.subs(YdF false))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgVd q:List.In q(Qcr.subs(YdF false)) ->Yov q=true ->YNC q=true.
Proof.
intros I B;pose proof(proj1(forallb_forall _ _)YkMk q I)as X;cbv beta in X;rewrite B in X;exact X.
Qed.

 
Theorem Ya5u {F}(start site:state 64 F):
mapped start ->reached QG.entry_call start Ydd site ->
exists en mid,reached QG.entry_call start Yar en /\
evaluate(Qc1.fresh_tx_call,en)=(None,mid) /\
caller_path Yov Ydd site(YdF false)mid.
Proof.
intros M Site.
destruct ordinal_transaction_origin as(Closed & Root & Bad & Only).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p & en & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
destruct receipt_index_checks as(Ex & Check & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
rewrite Ya02 in Way.
destruct(Y0Q _ _ _ _ _ _ Way YgY8)as(mid & Ev & R).
exists en,mid;split;[exact Seen|split;[exact Ev|]].
exact(YfzF YNC Yov _ _ _ _ R Yfu7 YgVd).
Qed.
End QaaC.

Module QbKt.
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
Import Qnr QbrA QaHB QbMD QUt QbVY QY QT QU QgZ Qap QaJ QaF Qak QaE Qgx QaaC QaM QQ QJw Qid Qc2 QaH QJ Qag QkZ QajO QN Qay Qbh QgS QPh Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ya8q {F} mark target(u s:state 64 F)key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)) /\
reached(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)).
Proof.
intros Off P;inversion P;subst;try congruence.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eassumption|]]].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.

 
Theorem YkJP {F}(s site:state 64 F)target tail ev request:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "gw")request ->
caller_path Yhe target site(YaKb tail)s ->
exists next child,caller_path Yhe target site tail next /\
FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
reached(YaKb tail)s tail next /\YD next ev /\spendable next ev+w2n child=spendable s ev.
Proof.
intros M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold YaKb in Path.
destruct(Ya8q Yhe target site s(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")Ye0j(Seq YbVJ tail)eq_refl Path)as(pc & ls & rt & v & mid & (vs & A & L & _) & Calc & More & Visit).
cbn[Ye0j OPT_MMAP]in A;change(eval s Yhs4)with(Some YIc)in A;
change(eval s(loc "gw"))with(FLOOKUP(locals s)(strlit "gw"))in A;rewrite Gw in A.
destruct(eval s(Ya7(strlit "ev")64))as[val|]eqn:G;[|discriminate A].
destruct(YPI _ _ _ G)as([left] & ->);injection A as <-.
fold(ValWord left)in L;rewrite C in L;pose proof(YkJL request left)as RL;rewrite RL in L;injection L as <- <- <-.
destruct(YkJF(dec_clock s)mid request left v C Calc)as(child & -> & Clamp & Frame).
unfold Yx in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc)as Cm;change(code mid=code s)in Cm.
set(cont:=set_var(strlit "mcg") (panSem.RStruct[ValWord child;ValWord child]) (set_locals(locals s)mid))in *.
destruct(Y0Q _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(YaQ YI YbVJ cont)as(j & W).
destruct(YBG cont next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & Args & Look & Pay & _ & -> & _).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]))by
(unfold cont;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval loc]in Args;rewrite Mcg in Args;injection Args as <-.
change(code cont)with(code mid)in Look;rewrite Cm,C,Yagr in Look;injection Look as <- <- <-.
exists(set_locals(locals cont)paid),child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YP _ _ _ _ Calc M).
assert(E:YD mid ev)by(unfold YD;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in * end.
split.
- destruct(Yc5c _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(YD mid e)in Ptr;unfold YD in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(YcK5 entry paid ev before child rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(YD paid ev);unfold YD;rewrite Gp;exact E.
- change(spendable paid ev+w2n child=spendable s ev).
rewrite(YaGa entry paid ev child rv Mid Fr E eq_refl Pay).
change(spendable mid ev=spendable s ev);unfold spendable,Qbh.Ybh,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QbKt.

Module Qc15.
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
Import Qnr QfI QbKt QbMD QboA QUt QbVY QY Q44 QT QU QgZ Qap QaE QdQ QaaC QaM QQ Qab QaH QJ Qag Qaa QN Qay Qbh QgS QahO QPh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YhtM {F} target(s site:state 64 F)ev access tail:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "access_cost")access ->
caller_path YsJ target site(Ycew tail)s ->
exists next,caller_path YsJ target site tail next /\
reached(Ycew tail)s tail next /\YD next ev /\spendable next ev+w2n access<=spendable s ev.
Proof.
intros M Fr Act A Path.
pose proof(proj1 M)as C.
unfold Ycew in Path.
destruct(Ya8q YsJ target site s(strlit "need")One(strlit "add_sat")
[YG4 "access_cost";RField 0(YG4 "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YG4 "need"])tail)
eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(YsA 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yx in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args;change(eval s(YG4 "access_cost"))with(FLOOKUP(locals s)(strlit "access_cost"))in Args;rewrite A in Args.
destruct(eval s(RField 0(YG4 "x")))as[memory_cost|];[|discriminate Args];injection Args as <-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(Ybkq entry mid access val ltac:(unfold Ya;change(FLOOKUP((FEMPTY |+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee & -> & Bound)end.
set(entry:=set_var(strlit "need") (ValWord fee) (set_locals(locals s)mid))in *.

destruct(Y0Q _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(YaQ YI(panLang.Call(Some(None,None))(strlit "charge_gas")[YG4 "need"])entry)as(j & W).
destruct(YBG entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert(Need:Ya entry(strlit "need")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn[YG4 eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,Yagr in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YP _ _ _ _ Call M).
assert(E:YD mid ev)by(unfold YD;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(Yc5c _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(YD mid e)in Ptr;unfold YD in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(YcK5 debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(YD paid ev);unfold YD;rewrite Gp;exact E.
- change(spendable paid ev+w2n access<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YaGa debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qbh.Ybh,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Lemma YhtP {F} target(s site:state 64 F)ev tail:
mapped s ->YG ev ->YD s ev ->
caller_path YsJ target site(Y0z tail)s ->
exists next,caller_path YsJ target site tail next /\
reached(Y0z tail)s tail next /\YD next ev /\spendable next ev+100<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold Y0z in Path.
destruct(YS3 _ _ _ _ _ _ _ _ Path eq_refl)as(init & [= <-] & SeqPath).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in *.
assert(First:reached(Y0z tail)s(Seq YayR(Ycew tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y0Q _ _ _ _ _ _ SeqPath eq_refl)as(after & Step & Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(A:Yx after=Yx s /\exists fee,Ya after(strlit "access_cost")fee /\100<=w2n fee).
{
rewrite(evaluate_eqn YayR)in Step;unfold YayR at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;
destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as <-.

split;[reflexivity|exists(n2w 3000);split;[|vm_compute;discriminate]].
unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as <-.
split;[reflexivity|exists(n2w 100);split;[|vm_compute;discriminate]].
unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same & fee & Bind & Floor).
assert(E:YD after ev)by(unfold YD;rewrite(f_equal snd Same:globals after=globals s);exact Act).
destruct(YhtM _ _ _ _ _ _(path_mapped _ _ _ _ M Rafter)Fr E Bind Next)as(u & Walk & R & Eu & Paid).
exists u;split;[exact Walk|split;[exact(Yn _ _ _ _ _ _ Rafter R)|split;[exact Eu|]]].
unfold spendable,Qbh.Ybh,Yj in Paid|-*;rewrite(f_equal fst Same:memory after=memory s)in Paid;lia.
Qed.
End Qc15.

Module Qa8z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaM.
Open Scope N_scope.

 
Lemma YSF {F} (stop cut:prog 64->bool)target(site:state 64 F)body h first:
caller_path stop target site body h ->
prefix_target(fun p=>stop p || cut p) []body=Some first ->stop first=false ->
exists x,caller_path cut first x body h /\caller_path stop target site first x.
Proof.
intros P;induction P;intros Check Before.
- destruct target;cbn[prefix_target]in Check;rewrite H in Check;injection Check as <-;congruence.
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Dec k sh e b))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_dec;eassumption].
+ destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_dec;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Seq a b))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_seq;eassumption].
+ destruct(_ && _)%bool in Check;[|discriminate].
destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_seq;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(DecCall k sh f args q))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_bind;eassumption].
+ destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_bind;eassumption|exact B].
Qed.
End Qa8z.

Module QbzZ.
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
Import Qc15 Qa8z Qb3Y QUt QT QU Qap Qbu QaE Qgx QaM QQ Qbtc Qab QhY QJ Qa8 Qaa QN QgS QahO QPh QQM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Access.
Context {F:Type} (ev:word 64).
Definition Yau7(s t:state 64 F):=YD s ev ->YD t ev /\spendable t ev<=spendable s ev.
Lemma Ydp9 s:YaXV Yau7 s s.
Proof. intros E;split;[exact E|reflexivity]. Qed.
Lemma Ydqb s u t:YaXV Yau7 s u->YaXV Yau7 u t->YaXV Yau7 s t.
Proof. intros A B E;destruct(A E)as(Eu & I);destruct(B Eu)as(Et & J);split;[exact Et|eapply N.le_trans;eassumption]. Qed.
Lemma YbDT root(start:state 64 F):mapped start->YG ev->
Yc5d Yau7 root start(strlit "charge_gas").
Proof.
intros M Fr s args p ls rt t val(vs & Args & Look & Clock)R Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 M)as Code.
assert(C:code s=Yi)by(change(code(set_locals ls(dec_clock s))=Yi);rewrite(YlG _ _ _ _ R);exact Code).
assert(D:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context[if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as[[amount]| |];try discriminate Ty;injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(A:Ya entry(strlit "amount")amount)by(change(FLOOKUP(FEMPTY |+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).

change(Yau7 s t);intros E.
destruct(YI8 entry t ev val E Run)as(G & _).
split;[unfold YD;rewrite G;exact E|].
pose proof(YaGa entry t ev amount val Me Fr E A Run)as Debit.
change(spendable t ev+w2n amount=spendable s ev)in Debit;lia.
Qed.
Definition Ydjj(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f))
(List.map strlit["stack_pop";"to_address_masked";"extend_memory_cost2";"is_warm_address"]).


End Access.
End QbzZ.

Module Qb3Z.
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

Import Qh1 Qb3Y QaHY QbzZ QY QT Qnv QmM Qy3 QZ Qap QaE Qij QQ Qab QhY Qac QN Qbh QgS QeN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbKS {F} root(start:state 64 F)ev f:
mapped start ->YG ev ->Ydjj f=true ->
Yc5d(Yau7 ev)root start f.
Proof.
intros M Fr Name x args body ls rt z v En At Body.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 Mx)as C;change(code x=Yi)in C.
change(Yau7 ev en z);intro Ev.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.YaX9)as ->.
destruct(YBw en ev 16 Mx Fr Ev ltac:(lia)eq_refl)as(sp & Sp).
destruct(YDF en z ev sp v Ev Sp Body)as(G & _ & Words).
split;[unfold YD;now rewrite G|].
unfold spendable,Ybh,Yj;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
- assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.

assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[unfold YD;rewrite(proj1(Ywr en z ev v C Ev ltac:(lia)Body));exact Ev|].
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj en ev i).
{ intros i I;unfold Yj;apply(proj2(Ywr en z ev v(proj1 Mx)Ev ltac:(lia)Body));rewrite Yq by lia;lia. }
rewrite(YLH en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.

- assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yj en ev 32)as[len]eqn:R.
destruct(YS9 en z ev len v C Ev R Body)as(W & G).
split;[unfold YD;now rewrite G|unfold spendable,Ybh,Yj;now rewrite W].

- assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Has:@Yag5 F(Yh guestFn_htab_has)).
{ eapply(@YBX F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_find_leaf") || bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
- eapply(Ya6H _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact YzV].
- eapply(Ya6H _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);[vm_compute;reflexivity|exact YZc]. }
assert(Warm:@Yag5 F(Yh guestFn_is_warm_address)).
{ eapply(@YBX F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_has")));[|vm_compute;reflexivity].
intros f G;apply bool_decide_spec in G;subst f;eapply(Ya6H _[(strlit "t",One);(strlit "key",One)]guestFn_htab_has One);[vm_compute;reflexivity|exact Has]. }

pose proof(Warm en z _ C Body)as Eq.
change(Yl z=Yl en)in Eq.
change(YD(Yl z)ev /\spendable(Yl z)ev<=spendable en ev).
rewrite Eq;split;[exact Ev|reflexivity].
Qed.
End Qb3Z.

Module QbnC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qbe Qh1 Qaa3 QDj QPb QWK QaAo Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE Qp1 QpV QxX QQ QjR QeV Qer Qab QJ Qag QbA Qj6 QkZ QN Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition Y1M(p:prog 64):=match p with
| Seq _(DecCall k _ _ _ _)=>bool_decide(k=strlit "dl")
| _=>false end.
Definition YbTc f0:=before_mark Y1M(YdN(Yh f0)).
Definition Yae0 f:=YGO f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Lemma YflB f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yj7(fun _=>false)(effect_function Yae0 5)(YbTc f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).

Lemma YhtU(e y:state 64 F)f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
Live e ->evaluate(YbTc f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

refine(Yzp _ e Live T _(Yoq _ _ Live T Yae0 _ M 5)M(fun _=>false)_ _(YflB f0 Kind)e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yae0 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YcaN o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).

Qed.
End Prefix.
End QbnC.

Module Qazp.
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
Import Qbe Qh1 QbnC QEj QHj Qxl QT Qnv Qga QcK QZ Qap QaF QbV Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab QJ Qag QbA Qj6 QN Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition Ylv {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x /\Ydp x ev.

Lemma YapP {F} stmt(e y o:state 64 F)ev rec r:
Yj7 YqI(effect_function Yae0 5)stmt=true ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
Ylv o ev rec e ->evaluate(stmt,e)=(r,y) ->YaU r ->Ylv o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=Ylv o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _(I & L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(Yrs x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(Yzp _ e Q T _(Yoq _ _ Q T Yae0 _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yae0 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(YazC _ e ev rec M Fe Gap site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact(conj Ix Len)].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(YazC _ e ev rec M Fe Gap site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
split.
2:{ apply(Yrs x z ev Len);apply Mem;left;rewrite Yq by lia;lia. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].

- intros q Sp x r0 z At(Ix & Len)Body Fl;destruct q;try discriminate Sp.
split;[exact(YarP x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl)|].
apply(Yrs x z ev Len).
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e0)as[[[dst]| |]|]eqn:A,(eval x e1)as[v|]eqn:V;
try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sp Ev A V)as(i & wv & In & -> & ->).

apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body))).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;cbn in In;destruct In as[<-|[<-|[]]];discriminate.
Qed.

Lemma YGW {F}(o x y:state 64 F)ev rec:
Yx y=Yx x ->Ylv o ev rec x ->Ylv o ev rec y.
Proof.
intros E(I & L);split;[exact(rjbL_data o x y ev rec E I)|].
apply(Yrs x y ev L);now rewrite(f_equal fst E:memory y=memory x).
Qed.

Lemma Ydf5 {F}(h y o:state 64 F)ev rec f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped h ->YG ev ->w2n rec+104<=w2n ev ->Ylv o ev rec h ->
evaluate(YbTc f0,h)=(None,y) ->Ylv o ev rec y.
Proof.
intros Kind M Fr Gap H E.
assert(Check:Yj7 YqI(effect_function Yae0 5)(YbTc f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YapP _ h y o ev rec None Check M Fr Gap H E Logic.I).
Qed.
End Qazp.

Module Qb30.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao Qbu QaM Qbtc QJ Qac QN.
Open Scope N_scope.


Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Definition Ycwi root(start:state 64 F)f:=forall site s args p ls rt t v,
YJ site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->P t.
Local Opaque evaluate Yi.
Lemma YfbL root(start:state 64 F)allow
(env:forall f,allow f=true ->Ycwi root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;trivial.
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
intro Ps;
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u(set_locals(locals s)u)eq_refl(env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
Qed.

Lemma prefix_price_sound root(start:state 64 F)allow
(env:forall f,allow f=true ->Ycwi root start f)mark target u p s:
caller_path mark target u p s -> prefix_gas mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn[prefix_gas]in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply(Data s);[reflexivity|exact Ps]].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply YfbL;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply(Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End Qb30.

Module Qca5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QaAU QUK QauI Qas QT QXl QGP Qfq Qb8 Qap QaD QaV Qkl QQ Qgf Qab Qao QJ Qac QkZ QN Qy8 Qam QKi Qact Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yb60(h:S)f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
YJ site f args ->reached(YdN(Yh f0))h site x ->
Live ev rec(ev+n2w 112)%w x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec(ev+n2w 112)%w z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Lemma YgJW h f0 ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->

w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->

Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->(forall q,w2n rec<=w2n q ->memory z q=memory x q)) ->

Yb60 h f0 ev rec.
Proof.
intros Kind H Before After Arena M Fr Gap Stack Init Safe Price Lookup.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YbwK s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(YaQ3 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Ygx opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(YbkX opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|intros q Q;apply High;pose proof(Ycz x ev rec(proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(YdN(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(YZ4 en z val(fun y=>Live ev rec a y /\(forall q,w2n rec<=w2n q ->memory y q=memory x q))Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(Ycz s ev rec Stack);lia].
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp).

Qed.
End Loss.
End Qca5.

Module Qc16.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp QDj QaeS QEj Qaf6 QWp QarQ QSD Qb30 Qca5 QPW QbzZ QaAU QUK QWK QaAo QsI Qas QHj QY QT Qb8 Qga QZ Qap QaD QaV QdN QaM QxX QQ Qbtc QJ Qac Qag QkZ QN Qbh QgS QPh Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Ykfm h f0 ev rec target x u p:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yb60 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(YdN(Yh f0))h p x ->
caller_path YsJ target u p x ->prefix_gas YsJ middle_calls p=true ->
Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R & C);split.
- intros L Input;exact(YFZ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypn x0 z ev ->(Links ev x0 /\Tables x0 /\Yk1 s x0 ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x0 z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x0 z ev msg Saved(YOI x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec y)).
refine(prefix_price_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E(Ly & Y & V);split.
+ exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After
(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Ly).
+ split;[|intros o View;exact(YGW o y z ev rec(f_equal(@Yx _)E)(V o View))].
change(spendable(Yl z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At(Iy & Y & V)Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(YahM s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\Yk1 s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(YjI _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(YazC _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(YbDT ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YbQc _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybh,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(Yrs y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
End Loss.
End Qc16.

Module Qb31.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbnC QDj QaeS Qaf6 QWp QarQ QSD QPW QaAU QUK QWK Qvg Qas QY QT Qb8 Qap Qbu QbQ QaD QpV QdN Qkl QaM QQ Qac Qag QkZ QN QahO Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Theorem YbBy {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\Yl t=Yl u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t & Tail & Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t & Tail & Mem);destruct H0 as(vs & Args & Look & Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YgGt start0 kb0 h f0 ev rec u:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->caller_path Y1M(after_access(YdN(Yh f0)))u(YdN(Yh f0))h ->
Live ev rec(ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive)Init Seed Walk.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(YbBy _ _ _ _ _ Walk)as(y & Run & E).
refine(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After
(f_equal(@Yx _)(eq_sym E))(f_equal(@memaddrs _ _)(eq_sym E))(f_equal(@be _ _)(eq_sym E))_).
refine(YhtU s bs tx msg fence first ev rec a Fr Gap Cls
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qb31.

Module QcIQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qc15 QbnC Qap Qbu QaE QaM QQ QkZ QgS QahO QPh.
Open Scope N_scope.

Lemma YgGs {F} target(x:state 64 F)body h:
caller_path YsJ target x body h ->
prefix_target(fun p=>Yhe p ||YsJ p) []body=Some target ->
Yhe target=false ->
caller_path YsJ(YdN target)x(YdN body)h.
Proof.
intros Path;unfold YdN;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yhe YsJ orb]in Test.
cbn[before_mark Yhe];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target Yhe YsJ orb]in Test.
destruct(_ && _)%bool in Test;[|discriminate].
cbn[before_mark Yhe];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yhe(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Lemma YgGl {F} (s w:state 64 F)ev tail:
mapped s ->YG ev ->YD s ev ->Y1M tail=true ->
caller_path Y1M tail w(Y0z tail)s ->
spendable w ev+100<=spendable s ev.
Proof.
intros M Fr E Hit Path.
 
assert(P:caller_path YsJ(request_site Skip)w(Y0z(request_site Skip))s).
{ unfold Y0z,Ycew in *.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
match goal with H:caller_path _ _ _(Seq _ _)_ |- _ =>inversion H;subst end;[discriminate|].
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_ |- _ =>inversion H;subst end;[discriminate|].
eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|].
match goal with H:caller_path _ _ _(Seq(Call _ _ _)_)_ |- _ =>inversion H;subst end.
{ destruct tail;first[discriminate Hit|discriminate H]. }
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ ?t _ ?t _ |- _ =>inversion H;subst;try congruence end.
apply at_mark;reflexivity. }
destruct(YhtP _ _ _ _ _ M Fr E P)as(u & Q & _ & _ & Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
End QcIQ.

Module Qc17.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb3Z QbnC Qazp Qa8z Qb3Y QWp QSD Qc16 Qb31 Qca5 QbzZ QcIQ QaAU QUK Qvg Qas QaFA QT Qb8 Qga Qap Qbu QaE Qgx QbQ QaD Qkl QaM QQ Qbtc Qab QJ Qac Qag QkZ QN QgS QahO QPh QQM Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YgGC start kb h op ev rec x:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdN body in
(op=244 \/op=250) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yb60 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
caller_path YsJ(request_site(YME body))x body h ->
Live ev rec(ev+n2w 112)%w x /\spendable x ev+100<=spendable s ev /\
(Ydp s ev ->Ylv s ev rec x).
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Path.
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
pose proof(YgGt s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
assert(Check:prefix_gas YsJ middle_calls(after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(Ykfm s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec _ v x _
Mh Fr Gap Stack Before After Writers(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(L & J & Keep).
split;[exact L|split;[lia|]].
intros Len;apply Keep.
destruct(YbBy _ _ _ _ _ Init)as(y & Eval & Same).
apply(YGW s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
refine(Ydf5 h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YGW s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End Qc17.

Module QcIR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QaHB QbKt Qci QY QT Qah QU QXc Qy7 Qax Qce Qap QbV Qbu Qbw QaE Qgx QrS QaaC Qa0 QaM QQ QjR QaMl Qaf QJ QkZ QajO QN Qbh QgS QPh QbU Qa7.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Definition YccM op:=before_mark Yhe(YapX op).
Lemma Yly2 {F} op(s t:state 64 F)ev:
(op=244 \/op=250) ->code s=Yi ->YD s ev ->evaluate(YccM op,s)=(None,t) ->
YD t ev /\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbXS(YuS[72])(fun _ _=>false)YGO(YccM op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:YoO(YccM op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")Yme(YccM op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yao _ _(proj1 active_writer_table)(YccM op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:YeI(YccM op)s addr).
{ apply(YbXT(YuS[72])(fun _ _=>false)YGO _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(Yeh YY2 YGO setup_reads_only u f args b ls rt(YN _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaT YY2 YGO setup_reads_only _(set_locals ls(dec_clock u))_ st(YN _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(Yzq _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i & w & [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(YgH(YccM op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.

Lemma Ykmz {F} op target(site s:state 64 F)ev:
(op=244 \/op=250) ->mapped s ->YD s ev ->
caller_path Yhe target site(YapX op)s ->
spendable site ev=spendable s ev.
Proof.
intros Kind M Ev Path.
destruct(YfW _ _ _ _ _ Path)as(z & Run & Same).
destruct(Yly2 op s z ev Kind(proj1 M)Ev Run)as(_ & Keep).
unfold spendable,Ybh,Yj;rewrite <-(f_equal fst Same:memory z=memory site).
rewrite !Keep by(intro E;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.
End QcIR.

Module Qbw3.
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
Import Qnr Qazp QLx QEj QcIR Qci QhS Qap Qa0 QpV QaM QQ Qbp Qab QaMl QaH QJ QkZ QN SiteEm QG Qay QgS.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Ybrl {F}(start s t o:state 64 F)ev rec args:
mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->
YG ev ->w2n rec+104<=w2n ev ->Ylv o ev rec s ->evaluate(discard "extend_memory" args,s)=(None,t) ->
mapped t /\Ylv o ev rec t /\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap View Call.
pose proof View as(((St & _) & Buf & Arena) & Len).
assert(Stack:YhM s ev rec)by exact(conj St Len).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YP _ _ _ _ Call Ms)|].
destruct(YaQ YI(discard "extend_memory" args)s)as(j & W).
destruct(YBG s t _ _ j Call W)as(vs & p & ls & rt & rv & z & grade & Args & Look & Body & _ & -> & _).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(Yeqb QG.entry_call start _(proj1 M)eq_refl Hit)as(amount & Arg & Small & _).
destruct(YX4 start s ev rec M Fr Gap _ z amount rv Hit Ms
(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((_ & Aligned) & Pay).
split;[split;[|exact Aligned]|exact Pay].
exact(YEE start s z o(discard "extend_memory" args)ev rec args _ _ _ _(proj1 M)At(conj eq_refl eq_refl)Ms Fr Gap(proj1 View)Enter Body Logic.I).
Qed.

Lemma Yduw {F} op(o s t:state 64 F)target ev rec:
(op=244 \/op=250) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ylv o ev rec s ->
caller_path Yhe target t(YapX op)s ->
Ylv o ev rec t /\spendable t ev=spendable s ev.
Proof.
intros Kind M Fr Gap View Walk.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as E.
split;[|exact(Ykmz op _ t s ev Kind M E Walk)].
destruct(YfW _ _ _ _ _ Walk)as(y & Eval & Same).
apply(YGW o y t ev rec(eq_sym Same)).
refine(YapP _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End Qbw3.

Module Qc18.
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
Import Qnr QLx QEj QaHB QcIR QT QU QhS Qap QaE Qgx QbQ QrS Qa0 QaM QQ Qbp Qab QaMl QaH QJ QkZ QajO Qaa QN SiteEm QG Qay QgS QPh Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiGt {F}(start s t:state 64 F)ev rec args:
mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
Yab s ev ->Y7 s ->evaluate(discard "extend_memory" args,s)=(None,t) ->
mapped t /\YD t ev /\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap Stack Buf Arena Call.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YP _ _ _ _ Call Ms)|].
destruct(YaQ YI(discard "extend_memory" args)s)as(j & W).
destruct(YBG s t _ _ j Call W)as(vs & p & ls & rt & rv & z & grade & Args & Look & Body & _ & -> & _).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(Yeqb QG.entry_call start _(proj1 M)eq_refl Hit)as(amount & Arg & Small & _).
destruct(YX4 start s ev rec M Fr Gap _ z amount rv Hit Ms
(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((((E & _) & _) & _) & Pay).
exact(conj E Pay).
Qed.
End Qc18.

Module QbO8.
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
Import QfI Qa8z QasW QEj QaHB Qc18 QY QT QU Qgw Qb8 Qga Qap QaE Qgx QbQ QaM QQ Qbp Qab QoB QbD QJ Qag QkZ QajO Qaa QN QG Qbh QgS QPh Qj3 QQM Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YdOz {F} target(site s:state 64 F)tail:
code s=Yi ->caller_path Yhe target site(request_site tail)s ->
exists x request,caller_path Yhe target site(YaKb tail)x /\
reached(request_site tail)s(YaKb tail)x /\
Ya x(strlit "gw")request /\Yx x=Yx s.
Proof.
intros C Path.
unfold request_site in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Ye4 _ Sv)as(request & ->).
pose proof Enter as(vs & Args & Look & Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(YsA 1 _ Check _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Same].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QbO8.

Module QbO9.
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
Import Qazp QbrA QaHB QbKt Qci QY QT QU Qap QaF Qak QaE Qgx QaaC QaM QQ QJ QkZ QajO QN Qbh QgS QPh Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YdR4:prog 64:=DecCall(strlit "started")One(strlit "generic_call") []Skip.
Lemma YkJX {F}(s site:state 64 F)target tail:
caller_path Yhe target site(YaKb(Seq YbVv tail))s ->
exists paid rest,caller_path Yhe target site(Seq YbVv tail)paid /\
evaluate(YbVv,paid)=(None,rest) /\caller_path Yhe target site tail rest /\
caller_path Yhe YdR4 paid(YaKb YdR4)s /\
caller_path Yhe YdR4 rest(YaKb(Seq YbVv YdR4))s /\
reached(YaKb(Seq YbVv tail))s tail rest.
Proof.
intros Path;unfold YaKb in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Y0Q _ _ _ _ _ _ P eq_refl)as(paid & Charge & More).
destruct(Y0Q _ _ _ _ _ _ More eq_refl)as(rest & Store & Exit).
exists paid,rest;split;[exact More|split;[exact Store|split;[exact Exit|]]].
split.
- eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|apply at_mark;reflexivity].
- split.
+ eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|].
eapply after_seq;[reflexivity|exact Store|apply at_mark;reflexivity].
+ unfold YaKb.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Store)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Charge)].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YdR3(s site o:S)op ev rec request gas:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped s ->YG ev ->YD s ev ->Ya s(strlit "gw")request ->
w2n rec+104<=w2n ev ->Ylv o ev rec s ->
caller_path Yhe(Y2l body)site(YaKb(YME body))s ->
eval site YGp=Some(ValWord gas) ->
exists rest,caller_path Yhe(Y2l body)site(YK7 body)rest /\
reached(YaKb(YME body))s(YK7 body)rest /\
Ylv o ev rec rest /\spendable rest ev+w2n gas=spendable s ev.
Proof.
intros body Kind M Fr Act Req Gap View Path Field.
assert(Shape:YME body=Seq YbVv(YK7 body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Path.
destruct(YkJX _ _ _ _ Path)as(paid & rest & Walk & Store & Exit & ToPaid & ToRest & Visit).
destruct(YkJP _ _ _ _ _ _ M Fr Act Req ToPaid)as(u & child & Stop & Mcg & _ & E & Debit).
assert(u=paid)by(inversion Stop;subst;try discriminate;reflexivity);subst u.
rewrite <-Shape in Walk.
assert(Stable:preserves_to Yhe(strlit "mcg")(YME body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen;unfold YGp in Field;cbn[eval]in Field;rewrite Seen in Field;injection Field as <-.

exists rest;split;[exact Exit|split;[rewrite Shape;exact Visit|]].
split.
- destruct(YfW _ _ _ _ _ ToRest)as(y & Eval & Same).
apply(YGW o y rest ev rec(eq_sym Same)).
refine(YapP _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
vm_compute;reflexivity.
- destruct(Yuk _ _ _ _ Store)as(v & V).
destruct(Yhd9 _ _ _ _ V)as(a & b & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ydy paid _ ev 184 E)V Store)as(_ & _ & Keep).
rewrite <-Debit;unfold spendable,Ybh,Yj.
rewrite !Keep by(intro H;apply Ydg in H;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.
End QbO9.

Module Qa9O.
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
Import Qazp Qa8z Qbw3 QasW QbO8 QaHB QbO9 QY QT QU Qgw Qb8 Qga Qap Qgx QrS QaaC Qa0 QaM QQ Qbp Qab QaMl QoB QJ QkZ QajO Qaa QN QG Qbh QgS QPh Qj3 QQM.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ycw6(start a h t:S)op ev rec ret:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->
YG ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(panSem.Return ret),t) ->
(forall x,caller_path YsJ(request_site(YME body))x body h ->
Ylv a ev rec x /\spendable x ev+2<=spendable a ev) ->
(forall en mid gas,reached body h Ybm en ->YlW en ->
Ya en(strlit "gas")gas ->Yaw en ev rec ->YdV a en ev rec ->
Ydp en ev ->spendable en ev+w2n gas+2<=spendable a ev ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
YlF a mid ev rec) ->
YlF a t ev rec.

Proof.
intros body Kind M At Fr Gap Run Before Launched.
refine(YknX op a h t ev rec ret Kind(path_mapped _ _ _ _ M At)Fr Gap Run _ Launched).
intros site pre gas Path Exec Data Field.
assert(Cut:prefix_target(fun p=>Yhe p || YsJ p) []body=Some(request_site(YME body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & After).
destruct(Before x Early)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Visit))as Mx.
destruct(YdOz _ _ _ _(proj1 Mx)After)as(u & request & Walk & Step & Req & Same).
pose proof(Yn _ _ _ _ _ _ Visit Step)as Local.
pose proof(Yn _ _ _ _ _ _ At Local)as All.

pose proof(YGW a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(YdR3 u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)
as(rest & More & R & Vr & Debit).
assert(Shape:YK7 body=Seq(discard "extend_memory"[YZ8])(YapX op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y0Q _ _ _ _ _ _ More eq_refl)as(z & Call & Tail).
destruct(Ybrl start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz & Vz & Drop).
destruct(Yduw op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack & Obs) & _) & Len) & Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybh,Yj;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End Qa9O.

Module Qdxx.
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
Import Qac Qaa Qj3.
Import QeV Qjn.
Local Opaque evaluate Yi.
Import Qajf Qnr.
Theorem YlxN {F}(s t:state 64 F)ev empty err gas:
Ya s(strlit "gas")gas ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->
exists u last branch,Ya u(strlit "gas")gas /\ (branch=YOy \/branch=snd Yw8) /\
reached Ybm s branch u /\
evaluate(branch,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last /\globals u=globals s /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run.
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in Run;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(Yara true _ _ _ _ _ _ err Run)as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YEM YDS _ x z err Code ltac:(vm_compute;reflexivity)Next)as(y & Clear & Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 x y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yara true _ _ _ _ _ _ err Body)as(v & last & V & Tail & End2).
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
assert(Loc:locals y=locals x).
{ destruct(YaQ YI YDS x)as(k & W).
destruct(YBG x y _ _ k Clear W)as(vs & p & ls & sh & rv & post & j & Args & Lookup & Call & _ & -> & _).
reflexivity. }
assert(Amt:Ya u(strlit "gas")gas).
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YTe(snd Yw8),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YTe,u))as[[r|]mid]eqn:Guard.
2:{ destruct(YblD _ _ Guard)as(-> & _).
exists u,last,(snd Yw8);split;[exact Amt|split;[now right|split]].
- exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold YTe in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst Yw8)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,YOy;split;[exact Amt|split;[now left|split]].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst Yw8))YOy panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qdxx.

Module QcIS.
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
Import asm.
Import Qnr Qd6 QaB QapL Qc14 QY QU Qqs Qv6 Qjf Qb8 Qap QaJ Qak QaE QWz Qaim Qa0 QpV QQ Qqk Qab QaH QahI Qcf QJ Qac QN Qay Qbh QgS Qj3 Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Import Qdxx Qcak Qajf Qvf QL9 QeV Qaw Qkw QZ.
Lemma YeZj {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(YHU,s)=(Some(Exception evm_tag rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(Exception evm_tag rv),t))in Run.

rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(discard "stack_push" args,s))as[[r|]u]eqn:Call.
- injection Run as -> ->.
destruct(YeoV s t args ev rv M Fr Ev(Yc1L _ _ Stack)Call)as(_ & _ & Data).
unfold spendable,Ybh,Yj;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;discriminate.
Qed.
Lemma YkFn {F}(s t:state 64 F)ev rec rv gas:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ya s(strlit "gas")gas ->evaluate(YOy,s)=(Some(Exception evm_tag rv),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:Ydo s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t rv(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t rv(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w & Cond & Push).
pose proof(Yagp s u s ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yagp u v s ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yb2A v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(YeZj w t ev rec rv(YP _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(YcL1 v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(YaYZ _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(YaYZ _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Ev;rewrite Ev in Act;injection Act as <-.
rewrite(proj2(Ybi _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as <-.
unfold spendable,Ybh,Yj in *.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite Total,Reg;pose proof(YaE0 reg gas);lia.
Qed.

Theorem YlxR {F}(s t:state 64 F)ev rec flag gas:
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ya s(strlit "gas")gas ->
evaluate(Ybm,s)=(Some(Exception evm_tag flag),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Ga Fr Gap Sx Gas Run.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).

destruct(YlxN s t ev empty flag gas Gas(proj1 M)Ev Empty Run)as(u & last & branch & Amount & Kind & At & Branch & End & Gl & Mem).
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
change(spendable(Yl t)ev<=spendable s ev+w2n gas);rewrite End.

destruct Kind as[->| ->].
- refine(N.le_trans _ _ _(YkFn u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybh;rewrite !Keep by auto;lia.
- assert(Gu:Y7 u)by(unfold Y7,YaL in *;rewrite Gl;exact Ga).
assert(Ar:child_arena u rec).
{ destruct Gu as(hp & fp & top & (_ & Fp & T) & _ & _ & _ & Ord & _).
destruct(proj1 Iu)as(_ & (b & cap & top1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(YcDH u last rec flag(path_mapped _ _ _ _ M At)Gu Ar Branch)as(_ & Words).
assert(Same:forall i,i=64 \/i=192 ->Yj last ev i=Yj u ev i).
{ intros i I;apply Words;right;rewrite Yq by(destruct Fr as(_ & Rf & _);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
change(spendable last ev<=spendable s ev+w2n gas).
unfold spendable,Ybh;rewrite !Same,!Keep by auto;lia.
Qed.
End QcIS.

Module Qc19.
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
Import asm.
Import Qd6 QaB QasW QbSR QcuN QHj QeL QFK QY QT QU Qqs Qv6 Qgw Qjf Qb8 Qga QcK Qap QaJ Qak QaE QCD QWz Qaim Qbr QpV QQ QEi Qer Qqk Qab Qbq Qao QJ Qbv Qac Qag Qae0 Qamt QN QgS Qj3 Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QcIS Qcak Qba3 QavU Qajf QeV Qaw Qkw QZ.
Lemma YkFp {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(YOy,s)=(Some(Exception evm_tag rv),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:Ydo s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t rv(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t rv(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w & Cond & Push).
pose proof(Yagp s u s ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yagp u v s ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yb2A v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(YaJj YHU w t ev rec 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push eq_refl).
rewrite(YdIN v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(YaYZ _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(YaYZ _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Ev;rewrite Ev in Act;injection Act as <-.
rewrite(proj2(Ybi _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold Yj;rewrite Other,Keep by(intro E;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.

Theorem YhhM {F}(a s t:state 64 F)ev rec flag gas:
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ya s(strlit "gas")gas ->YdV a s ev rec ->Ydp s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(Ybm,s)=(Some(Exception evm_tag flag),t) ->
YqH a t ev rec.
Proof.
intros M Ga Fr Gap Sx Gas Obs Len Budget Run.

assert(Ar:child_arena s rec).
{ destruct Ga as(hp & fp & top & (_ & Fp & T) & _ & _ & _ & Ord & _).
destruct Sx as(_ & (b & cap & top1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(YbZP s t ev rec flag M Fr Gap Ga Ar Sx Run)as(((Et & Rt & Em & _) & _) & Keep).
split;[exact Et|split;[exact Rt|split;[exact Em|]]].
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split;[|exact(N.le_trans _ _ _(YlxR s t ev rec flag gas M Ga Fr Gap Sx Gas Run)Budget)].
apply(Yrs s t ev Len).
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(Ybz9 s t ev empty flag(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yj u ev 32).
- destruct Cases as[->| ->].
+ exact(YkFp u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+ assert(Gu:Y7 u)by(unfold Y7,YaL in *;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena;rewrite Gl;exact Ar).
apply(proj2(YcDH u last rec flag(path_mapped _ _ _ _ M At)Gu Au Branch)).
right;rewrite Yq by(destruct Fr as(_ & Rf & _);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mem;intros i I E;cbn[List.In]in I;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
End Qc19.

Module QbeM.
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
Import Qazp Qa8z Qbw3 QasW QbO8 QaHB QbO9 QY QT QU Qgw Qb8 Qga Qap Qgx QrS QaaC Qa0 QaM QQ Qbp Qab QaMl QoB QJ QkZ QajO Qaa QN QG Qbh QgS QPh Qj3 QQM.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QavU Qc19 Qci QjN QG2 QCD QRJ QeV Qac Qag Qa8 Qat QjR Qaw.
Import extra.
Local Opaque Yh.
Theorem YdOy(start a h t:S)op ev rec ret:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->
YG ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->
(forall x,caller_path YsJ(request_site(YME body))x body h ->
Ylv a ev rec x /\spendable x ev+2<=spendable a ev) ->

(forall en,reached body h Ybm en ->Y7 en) ->
(evaluate(YdN body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->YqH a t ev rec) ->
YqH a t ev rec.
Proof.
intros body Kind M0 At0 Fr Gap Run Before Arena EarlyFault.
pose proof(path_mapped _ _ _ _ M0 At0)as M.
assert(Cut:prefix_target Yhe[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 body))QCD.after_started))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)
as[Early|(site & last & Path & Site & Bind)];[exact(EarlyFault Early)|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(res & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Yj9 body))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_ && _)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as -> _.
exfalso;refine(Yjh(after_started,_)_(eq_refl:evm_free Yeu after_started=true)_ _ Tail ret eq_refl).
exact(proj1(YP _ _ _ _ Body(path_mapped _ _ _ _ M At))).

- injection Bind as -> -> <-.
assert(First:List.nth_error(fst(Yj9 body))0=Some YGp)by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite(YlG _ _ _ _ Site),(proj1 M)in Look.
destruct(YcnW site _ _ _ _ _ First Args Look)as(gas & Arg & Gas).
change(YqH a(Yl t)ev rec);rewrite Exit.

assert(Paid:Yaw site ev rec /\YdV a site ev rec /\Ydp site ev /\
spendable site ev+w2n gas+2<=spendable a ev).
{ assert(P0:caller_path Yhe(Y2l body)site body h)by(unfold Y2l,Yj9;rewrite Cut;exact Path). clear Cut At;rename M into Mh;rename M0 into M;rename At0 into At.
assert(Cut:prefix_target(fun p=>Yhe p || YsJ p) []body=Some(request_site(YME body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ P0 Cut eq_refl)as(x & Early & After).
destruct(Before x Early)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Visit))as Mx.
destruct(YdOz _ _ _ _(proj1 Mx)After)as(u & request & Walk & Step & Req & Same).
pose proof(Yn _ _ _ _ _ _ Visit Step)as Local.
pose proof(Yn _ _ _ _ _ _ At Local)as All.

pose proof(YGW a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(YdR3 u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Arg)
as(rest & More & R & Vr & Debit).
assert(Shape:YK7 body=Seq(discard "extend_memory"[YZ8])(YapX op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y0Q _ _ _ _ _ _ More eq_refl)as(z & Call & Tail).
destruct(Ybrl start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz & Vz & Drop).
destruct(Yduw op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack & Obs) & _) & Len) & Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybh,Yj;now rewrite(f_equal fst Same:memory u=memory x)).
lia.

}
destruct Paid as(Stack & Obs & Len & Pay).
exact(YhhM a _ mid ev rec ret gas(path_mapped _ _ _ _ M At) (Arena _ At)Fr Gap
(Yei site(set_locals ls(dec_clock site))ev rec eq_refl Stack)Gas Obs Len
(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body).
Qed.
End QbeM.

Module QcjT.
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
Import Qbe Qh1 QbnC QEj QHj Qxl QT Qnv Qga QcK QZ Qap QaF QbV Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab QJ Qag QbA Qj6 QN Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Import Qazp QbzZ Qb3Z QavU Qy3 Qij QiY QWu QaE QgS Qbh QY Qh7.
Lemma YcLa {F}(h t:state 64 F)stmt ev r:
Yj7(fun _=>false)(effect_function Yae0 5)stmt=true ->
mapped h ->YG ev ->YD h ev ->
evaluate(stmt,h)=(r,t) ->YaU r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>YD x ev /\spendable x ev<=spendable h ev).
assert(Same:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y E;unfold Q,YD,spendable,Ybh,Yj;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(Same x z E)).
refine(proj2(Yzp _ h Q T _(Yoq _ _ Q T Yae0 _ M 5)M(fun _=>false)_ _
Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At(E & I)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold Yae0 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At(conj E I)Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(YbDT ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Fn)as ->.
exact(Same x z(Yafp(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+ apply bool_decide_spec in Cost;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(YbKS _ h ev(strlit "extend_memory_cost2")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(YbKS _ h ev(strlit "stack_pop")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qy3.YaX9)as ->.
exact(Same x z(YNo(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+ apply bool_decide_spec in Mask;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(YbKS _ h ev(strlit "to_address_masked")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* destruct Enter as(vs & _ & Lg & _);rewrite(proj1 Mx)in Lg.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- intros;discriminate.
Qed.

Lemma Ydf4 {F}(h t:state 64 F)f0 ev r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped h ->YG ev ->YD h ev ->
evaluate(YbTc f0,h)=(r,t) ->YaU r ->spendable t ev<=spendable h ev.
Proof.
intros Kind;exact(YcLa h t _ ev r(YflB f0 Kind)).
Qed.
End QcjT.

Module QcuO.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao Qbu QaM Qbtc QJ Qac QN.
Open Scope N_scope.



Import Qaf Qb30 QeV.

Import QT QbV QkZ QahO QjR Qp1.
Definition Ybp7 f:=middle_calls f ||YGO f.
Lemma YgP7 f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
prefix_gas(evm_free Yeu)Ybp7(after_access(YdN(Yh f0)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Lemma YfMe f:Ybp7 f=true ->f<>strlit "charge_gas" ->Yeu f=true.
Proof.
intros N Diff;unfold Ybp7 in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]];try contradiction;vm_compute;reflexivity.
- unfold YGO in N;apply Ymf in N.
assert(C:List.forallb Yeu YdWV=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _)C f N).
Qed.
End QcuO.

Module Qc2a.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao Qbu QaM Qbtc QJ Qac QN.
Open Scope N_scope.



Import Qaf Qb30 QeV.
Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Context(root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->Ycwi P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,
YJ site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate Yi.
Lemma Ylpk p:straight_gas allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run.
+ injection E as -> ->;exact(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps).
+ exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))E
(YfbL P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
- intros H s t err R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ _ At E)|exact(IHp2 B _ _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate 1.
intros H s t err R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
+ destruct(negb _)in E;discriminate E.
+ injection E as -> -> <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;auto).
refine(Data u _ _ _);[reflexivity|];refine(Fault m H _ s l body ls rt u err _ R Ps Enter Run);split;reflexivity.
Qed.

Hypothesis Code:code start=Yi.
Lemma YgFf(mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free Yeu p=true)
p:prefix_gas mark allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn[prefix_gas]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(Yjh(q,st) (YN _ _ Code _ _ Reach) (Stop q Mark)_ _ E err eq_refl)end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail(Data st(set_var _ _ st)eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+ injection E as -> ->;exact(Ylpk _ A _ _ _(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps).
+ exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left))E
(YfbL P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
End FaultPath.
End Qc2a.

Module Qdxy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp QDj QaeS QEj Qaf6 QWp QarQ QSD Qb30 Qca5 QPW QbzZ QaAU QUK QWK QaAo QsI Qas QHj QY QT Qb8 Qga QZ Qap QaD QaV QdN QaM QxX QQ Qbtc QJ Qac Qag QkZ QN Qbh QgS QPh Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qbe Qaf Qab QcuO Qc2a QjR Qp1 QbV QeV QWu Qam Qd9.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Ykfp h f0 ev rec err x u p:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yb60 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(YdN(Yh f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free Yeu)Ybp7 p=true ->
Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R & C);split.
- intros L Input;exact(YFZ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypn x0 z ev ->(Links ev x0 /\Tables x0 /\Yk1 s x0 ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x0 z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x0 z ev msg Saved(YOI x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec y)).

assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte(Ly & Y & V);split.
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(YGW o y z ev rec E(V o View))].
unfold spendable,Ybh,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(YgFf I _ _ _ Ybp7 _ _(proj1 M) (evm_free Yeu) (fun _ A=>A)p Check x u err Visit Walk
(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros f Name site y args b ls rt z val Here At(Iy & Y & V)Enter Body.
unfold Ybp7 in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qbe.arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(YahM s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\Yk1 s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(YjI _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(YazC _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(YbDT ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YbQc _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybh,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(Yrs y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.

- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YN _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z(Yafp(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+ exfalso;exact(Yjh(b,set_locals ls(dec_clock y))Cy(Yrw y f args b ls rt Cy Enter(YfMe f Name Other))_ _ Body val eq_refl).
Qed.
End Loss.
End Qdxy.

Module Qdxz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb3Z QbnC Qazp Qa8z Qb3Y QWp QSD Qc16 Qb31 Qca5 QbzZ QcIQ QaAU QUK Qvg Qas QaFA QT Qb8 Qga Qap Qbu QaE Qgx QbQ QaD Qkl QaM QQ Qbtc Qab QJ Qac Qag QkZ QN QgS QahO QPh QQM Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import QcjT Qdxy QcuO QavU QRJ QjN QeV Qxl Qer QaV QpV Qp1 QbV QeL QjR.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Ykgd start kb h op ev rec t err:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdN body in
(op=244 \/op=250) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yb60 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->

Ydp s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->YqH s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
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
pose proof(YgGt s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(Ykfp s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _
Mh Fr Gap Stack Before After Writers Site Body(YgP7 f0 Kind)V)as(_ & J & Keep).
destruct(YbBy _ _ _ _ _ Init)as(y & Eval & Same).
change(YqH s(Yl t)ev rec);rewrite Exit;apply(Final last).
+ apply Keep;apply(YGW s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
exact(Ydf5 h y s ev rec f0 Kind Mh Fr Gap Start Eval).
+ transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite <-Same.
exact(Ydf4 h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End Loss.
End Qdxz.

Module QbG3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QasW QWp QSD Qc13 Qc17 Qca5 Qbgk Qa9O Qvg Qas QT QU Qgw Qb8 Qan Qga Qap Qgx QbQ Qaj QaD Qkl QQ Qa6 Qai QoB QJ Qac Qaa QN QG QgS Qaz Qj3 Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Ykgq input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=Yaz op in let body:=Yh f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=244 \/op=250) ->
Yl h=Yl s ->
evaluate(body,h)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Ydp s ev ->
(forall en mid gas,reached body h Ybm en ->YlW en ->
Ya en(strlit "gas")gas ->Yaw en ev rec ->YdV s en ev rec ->
Ydp en ev ->spendable en ev+w2n gas+2<=spendable s ev ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
YlF s mid ev rec) ->
YlF s t ev rec.
Proof.

intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Launched.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ya7H s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.

refine(Ycw6 start s h t op ev rec ret Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run _ Launched).
intros x Path.
assert(W:Yb60 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(YgJW s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec
Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(YglA input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap). }
destruct(YgGC s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)
as(_ & Fee & View).
split;[exact(View Len)|lia].
Qed.
End Loss.
End QbG3.

Module Qbw4.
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
Import QAz QL6 QY QT QU QaJ Qak MessageFields QeT Qat Qid QN QaX.
Import QiG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.

Lemma YjGx {F} (s t:state 64 F)m parent gas bank ret :
Ya s(strlit "m")m -> Ya s(strlit "pm")parent -> Yake s gas bank ->

evaluate(YawQ,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\ Yj t m 40=panSem.Word gas /\ Yj t m 48=panSem.Word bank.
Proof.
intros M P(Sc & G & B & (a & b & c & d & Quad) & tr & st & dis & Tr & St & Dis).
rewrite checked_message_program;intro E.
destruct(YbmW YbZa _ _ _ _ _ M Sc YetY E)as(v & Lv & Fv & T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(YcM _ _ _ _ _ _ T)as(w & Put & T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw & Gas & Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(YcM _ _ _ _ _ _ T1)as(x & Put1 & T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx & Bank & Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(YcM _ _ _ _ _ _ T2)as(y & Put2 & T3).
pose proof(YeJB x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybi _ _ _ _ Put2)as(Ly & _).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(YbmW Ybie _ _ _ _ _ My Sy YeQH T3)as(z & Lz & Fz & T4).
assert(L:locals z=locals s)by congruence.
destruct(Yen1 z t m parent tr st dis ret)as(actual & Read & -> & Depth & Ft);
try solve[unfold Ya;rewrite L;assumption];try exact T4.

split;[reflexivity|split].
- unfold Yj;rewrite Ft,Fz,Fy,Fx;[exact Gas|frame_offsets| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
- unfold Yj;rewrite Ft,Fz,Fy;[exact Bank| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.

Lemma Ycja {F}(s t:state 64 F)fp sp gas bank ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->Yake s gas bank ->

evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\ Yj t m 40=panSem.Word gas /\ Yj t m 48=panSem.Word bank.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
destruct(Qid.YPI _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yb4d alloc u fp sp val C Sp Fp Ordered New)as(m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m /\ Ya entry(strlit "pm")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M & P).

exists m;exact(YjGx entry z m parent gas bank ret M P(YbWx s u parent m gas bank Args)Fields).
Qed.
End Qbw4.

Module QbjV.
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
Import Qbw4 QtN QkI Qqi QY QT Qkw QRm QU QZ Q8G Qsy QO9 QaM QcQ MessageFields Qat Qri Qbq QoB QkT QJ Qac Qa8 QN Qj3 Qbl QeK QnL.
Import QRE Q8a.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Lemma YcQT {F}(s:state 64 F)vs ls rt gas:
Ya s(strlit "gas")gas ->
extra.OPT_MMAP(eval s)YaFH=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn[YaFH List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.

Theorem YiU6 {F}(s t:state 64 F)ev empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybm s Qsy.child_msg_site v /\
evaluate(Qsy.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last /\YAr(strlit "gas"::Yay3)s v /\globals v=globals s /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply Yev7;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem YkP6 {F}(s t:state 64 F)ev rec tail empty forwarded:
Ya s(strlit "gas")forwarded ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yi9 ev rec tail ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybm s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 40=panSem.Word forwarded /\(exists bank,Yj site m 48=panSem.Word bank) /\
Yl t=Yl last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(YlW s ->YiL site m) /\transfer_arguments s site m.
Proof.
intros Arg C Ev Empty Arena Geo Run.
destruct(YiU6 s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qsy.child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YIp(dec_clock v)vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(YaTX(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(YOX(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).

assert(Gas:Ya v(strlit "gas")forwarded)by(unfold Ya;rewrite Slots by(now left);exact Arg).
pose proof(YcQT v vs ls rt forwarded Gas Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
unfold Ya in Input,Value;rewrite Input in Value;injection Value as <-.
destruct(Ycja(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)
Cv Sp Fp Order Typed Body)as(m' & [= <-] & Debit & Bank).
destruct(YUk(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbN _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].

split;[exact Debit|split;[exists bank;exact Bank|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YcnU v endc vs ls rt fp sp forwarded bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold Ya;rewrite Slots by(unfold Yay3;cbn;auto);assumption. }
intro Q;change(YiL endc m);eapply YbEu;[exact Cv|exact(YaxE s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End QbjV.

Module QaVq.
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
Import QbjV QY Qgg QT Qkw QU Qgw Qb8 Qga QZ Qap QaE Qbq QoB QkT QJ Qac QbFX Qa8 QN Qbh QgS Qj3 Qaw Qa7.
Import QRE.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Local Opaque evaluate Yi.
Theorem YaOe {F}(a s t:state 64 F)ev rec gas:
code s=Yi ->YG ev ->w2n rec+104<=w2n ev ->Y7 s ->
Yaw s ev rec ->YdV a s ev rec ->Ydp s ev ->
Ya s(strlit "gas")gas ->spendable s ev+w2n gas+2<=spendable a ev ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en fin ret m fp bank,
reached Ybm s(Yh guestFn_start_child)en /\
evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\
Ya en(strlit "cm")m /\Ya en(strlit "kind")(n2w 1) /\YiE en Yfw /\
YD en ev /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n rec /\
Yj en m 40=panSem.Word gas /\Yj en m 48=panSem.Word bank /\
(YlW s ->YiL en m) /\
transfer_arguments s en m /\globals en=globals s |+ (strlit "scratch_ptr",ValWord m) /\
(forall a,w2n a<scratchStart ->memory en a=memory s a) /\

YdV a en ev rec /\Ydp en ev /\spendable en ev+w2n gas+2<=spendable a ev.
Proof.
intros C Fr Gap(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _)
((Ev & Cur & (empty & Em) & _) & (base & cap & top & _ & _ & Top & Bound & _) & _)Obs Len Arg Credit Run.
rewrite Sp in Top;injection Top as <-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:Yi9 ev rec[])by(refine(conj Fr(conj Gap _));intros f I;contradiction).
destruct(YkP6 s t ev rec[]empty gas Arg C Ev Em Ar Geo Run)
as(site & last & m & fp' & sp' & At & Launch & Cm & _ & Sp' & Fp' & Fit & Room & G & Gas & (bank & Bank) & End & Keep & Quiet & Transfer).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
destruct(YgLT _ _ _ _ _ _(eq_trans(YlG _ _ _ _ At)C)Cm At Launch)
as(en & fin & ret & Hit & Start & Exit & Same & Msg & Kind & Keys & _).
exists en,fin,ret,m,fp,bank.
pose proof(f_equal(@memory 64 F)Same:memory en=memory site)as W.
pose proof(f_equal(@globals 64 F)Same:globals en=globals site)as Gl.
assert(High:forall i,i=32 \/i=64 \/i=192 ->memory en(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite W;apply Keep;right;split.
- rewrite Yq by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia);lia.
- intros off In Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in In;intuition lia. }
refine(conj Hit(conj Start(conj(eq_trans End Exit)(conj Msg(conj Kind(conj Keys _)))))).
unfold YD;rewrite Gl,G,!FLOOKUP_UPDATE.
refine(conj Ev(conj Cur(conj eq_refl(conj Fp(conj Low(conj Fit(conj(N.le_trans _ _ _ Room Bound)_))))))).
split;[unfold Yj;rewrite W;exact Gas|split;[unfold Yj;rewrite W;exact Bank|]].
split.
- intros Q;change(YiL(Yl en)m);rewrite Same;exact(Quiet Q).
- split.
{ intros sender recipient A B;unfold Yj;rewrite W;exact(Transfer sender recipient A B). }
split;[reflexivity|].
split;[intros q Below;rewrite W;apply Keep;left;lia|].
split.
+ intros q Link;rewrite W,Keep;[exact(Obs q Link)|].
right;destruct Link as([(i & Small & ->)|Hi] & _).
* split;[rewrite Yq by(pose proof(w2n_lt ev);lia);lia|].
intros off In Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;
change(dimword 64)with 18446744073709551616 in *;cbn in In;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
* split;[lia|];intros off In Eq;subst q;cbn in In;rewrite Yq in Hi by(pose proof(w2n_lt(ev+n2w off)%w);intuition lia);intuition lia.
+ split;[apply(Yrs s en ev Len);apply High;auto|].
unfold spendable,Ybh,Yj;rewrite !High by auto;exact Credit.
Qed.
End QaVq.

Module Qa7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbP Qiq QT Qah Qau Qax QTI Qce QdK QaE Qaj QQ Qai QcL Qf9 QJ Qag QkZ QNg QN QG Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.


Definition YdmW(p:prog 64):=match p with
|Dec k _ _(Seq(If _ _ _)_) => bool_decide(k=strlit "csnap")
|_=>false end.
Example child_observer:YdmW(Yh guestFn_start_child)=true.
Proof. reflexivity. Qed.
Example Ych3:forallb(YaE YdmW YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example child_init:forallb(YaE YdmW Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaMZ input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_start_child)en ->lower<=clock en ->Y7 en.
Proof.
intros D start U P R Time.
refine(YkX YdmW start en(Yh guestFn_start_child)lower Ych3 child_init
_ _ _ _ _ _(Yad guestAst _ s0 D)U P child_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.
End Qa7a.

Module Qbgr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbw QbU QpY Qaf QaV QJ Qao Qa3 QN QT.

Open Scope N_scope.
Local Opaque evaluate.

Import QtL.
Definition YAw {F}(s:state 64 F)(a:word 64):N:=
match memory s a with panSem.Word w=>w2n w end.
Lemma YbBi {F}(s t:state 64 F)a:
memory t a=memory s a ->YAw t a<=YAw s a.
Proof. intros E;unfold YAw;rewrite E;reflexivity. Qed.

Local Lemma word_store_cell {F}(s t:state 64 F)e v r a:
local_store_frame a(Store e v)s ->evaluate(Store e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[value|]eqn:Val;[|injection Run as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Store;injection Run as <- <-;[|reflexivity].
exact(YBi _ _ _ _ _ _(Frame dst value Dst Val)Store).
Qed.

Local Lemma byte_store_cell {F}(s t:state 64 F)e v r a:
local_store_frame a(StoreByte e v)s ->evaluate(StoreByte e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[[[w]| | ]|];try solve[injection Run as <- <-;reflexivity].
pose proof(Frame dst Dst)as Apart.
unfold mem_store_byte in Run;destruct(memory s _)as[old];destruct(classical_dec _)in Run;
injection Run as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Definition Yckz {F} a p(s:state 64 F):Prop:=
forall r t,evaluate(p,s)=(r,t) ->resumable r ->YAw t a<=YAw s a.
Definition YaBX {F} a(s:state 64 F)body ls:Prop:=
forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->
Yaf r ->YAw t a<=YAw s a.

Theorem YkLS {F} a p(s:state 64 F):
YoO p=true ->Ya4H p=true ->local_store_frame a p s ->
(forall q u,lchild p s q u ->Yckz a q u) ->
(forall f args body ls rt,YJ p f args ->QJ.entry_call s f args body ls rt ->
YaBX a s body ls) ->
Yckz a p s.
Proof.
intros Checked Handler Stores Lexical Invoke r t E Flow.
destruct p;try solve[apply YbBi;first[exact(f_equal(fun m=>m a)(YcBk _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m a)(YcBj _ _ _ _ _ _ _ E))|
exact(word_store_cell s t _ _ _ a Stores E)|exact(byte_store_cell s t _ _ _ a Stores E)|
discriminate Checked]|discriminate Checked].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>
destruct len;try discriminate Checked;apply bool_decide_spec in Checked;subst;
apply YbBi;exact(f_equal(fun m=>m a)(YcGc _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as <- <-;reflexivity]|
match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as <- <-.
exact(Lexical _ _(l_dec _ _ _ _ _ _ V S)_ _ Run Flow).
- destruct(evaluate(p1,s))as[[o|]u]eqn:Left.
+ injection E as <- <-;exact(Lexical _ _(l_seql _ _ _)_ _ Left Flow).
+ refine(N.le_trans _ _ _(Lexical _ _(l_seqr _ _ _ _ Left)_ _ E Flow)_).
exact(Lexical _ _(l_seql _ _ _)_ _ Left Logic.I).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(Lexical _ _(l_branch _ _ _ _ _ G))as Branch.
destruct(negb _);exact(Branch _ _ E Flow).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[o u]eqn:Run.
pose proof(Lexical _ _(l_wbody _ _ _ _ G Nz C)_ _ Run)as Body.
destruct o as[[]|];try solve[injection E as <- <-;exact(Body Flow)|
injection E as <- <-;exact(Body Logic.I)].
all:refine(N.le_trans _ _ _(Lexical _ _(l_wnext _ _ _ _ _ _ G Nz C Run ltac:(auto))_ _ E Flow)_);
exact(Body Logic.I).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction].
+ destruct(negb _)in E;[injection E as <- <-;contradiction|].
destruct o as[[[[kind key]|]caught]|];try solve[injection E as <- <-;exact(Body Logic.I)].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;
[destruct kind;exact(Body Logic.I)|contradiction].
+ destruct o as[[dst[[label[key handler]]|]]|];try solve[injection E as <- <-;exact(Body Flow)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|
injection E as <- <-;exact(Body Flow)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
cbn[Ya4H]in Handler;apply bool_decide_spec in Handler.
apply andb_true_iff in OK as[T V];apply bool_decide_spec in T.
exact(N.le_trans _ _ _(Lexical _ _(l_handler _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh T V)_ _ E Flow)
(Body Handler)).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body Flow)].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in OK as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(N.le_trans _ _ _(Lexical _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)_ _ Tail Flow)(Body Logic.I)).
Qed.
End Qbgr.

Module QcIT.
Import Base Classical.
Import words.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QtL Qh7 Qbw QbU Qnp Qcr QdP Ql1 QN QT Qax Qa3 QJ Qaf Qao.

Open Scope N_scope.
Local Opaque evaluate.

Import Qbgr.
Section ActivationFrame.
Context {F:Type}(summary:funname->bool)(root:prog 64)(start:state 64 F)(a:word 64).
Hypothesis code_fixed:code start=Yi.
Hypothesis checked:YoO root=true.
Hypothesis handlers:forall p s,reached root start p s ->Ya4H p=true.
Hypothesis stores:forall b en p s,act summary root start b en p s ->local_store_frame a p s.
Hypothesis calls:forall b en p s f args body ls rt,
act summary root start b en p s ->YJ p f args ->summary f=true ->
QJ.entry_call s f args body ls rt ->YaBX a s body ls.

Local Lemma YfmY(x:prog 64*state 64 F):
forall b en,act summary root start b en(fst x)(snd x) ->Yckz a(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros b en At.
pose proof(Yjv summary _ _ _ _ _ _ At)as Visit.
refine(YkLS a p s(Y0a _ _ _ _ code_fixed checked Visit)
(handlers p s Visit)(stores b en p s At)_ _).
- intros q t Step.
exact(IH(q,t)(YLd _ _ _ _(YwQ _ _ _ _ Step))
b en(act_step summary _ _ _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
destruct(summary f)eqn:Kind;[exact(calls b en p s f args body ls rt At Here Kind Entry)|].
set(entry:=set_locals ls(dec_clock s)).
assert(Callee:act summary root start body entry body entry).
{ exact(act1 summary root start b en p s f args body ls rt body entry
At Here Kind Entry(lr0 _ _)). }
pose proof(call_child p s f args body ls rt Here Entry)as Step.
pose proof(IH(body,entry)(YLd _ _ _ _ Step)body entry Callee)as Post.
intros r t Run Flow;apply(Post r t Run).
destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Theorem Yhv8:Yckz a root start.
Proof. exact(YfmY(root,start)root start(act0 _ _ _ _ _(lr0 _ _))). Qed.
End ActivationFrame.
End QcIT.

Module Qc2b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QmX Qcw QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles_gas(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_gas se a && ev_stores_avoid_handles_gas se b
|While _ b=>ev_stores_avoid_handles_gas se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_gas((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_gas(srem key se)b
|Store dst value=>match Yi5 dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?64) ||
((72<=?w2n offset) && (w2n offset+8*count<=?192)) ||
((200<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YiDD {F} p(s:state 64 F)q u se:
ev_stores_avoid_handles_gas se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_gas se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_gas]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YDD _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEb(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEb(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y6G se s _ key Shape);intros x Apart.
rewrite YgK by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YDD se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YiDy {F} root(start s:state 64 F)se p:
ev_stores_avoid_handles_gas se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_gas se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YiDD a u b t se' Ok Exact Edge).
Qed.

Theorem Ygh6 {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_handles_gas se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yi5 dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=64 \/
(72<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=192) \/
(200<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YiDy root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_gas]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Yaik se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_gas:
forallb(fun item=>negb(YYn(fst item)) || bool_decide(fst item=strlit "charge_gas") ||
ev_stores_avoid_handles_gas(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YYn].
Local Lemma YfTU {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YYn f=true ->f<>strlit "charge_gas" ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_gas(params f)body=true.
Proof.
intros Code Reach Other(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_gas _
(QnV.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked;destruct(bool_decide(f=strlit "charge_gas"))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
unfold params;rewrite D;exact Checked.
Qed.

Import QAP Q3q.

Theorem YgE0 {F}
summary(caller u:state 64 F)f args body ls rt e value offset dst v ev off b en:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
summary(strlit "charge_gas")=true ->
act summary body(set_locals ls(dec_clock caller))b en(Store e value)u ->
YG ev ->(off=64 \/off=192) ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Charge Act Record Outside Offset Address Value.
pose proof(Yjv _ _ _ _ _ _ _ Act)as Visit.
pose proof(YBm caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(YafR u e offset ev dst Offset At Address).
assert(Safe : w2n offset+8*LENGTH(flatten v)<=64 \/
(72<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=192) \/
(200<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{ inversion Act as[? ? Within|b0 e0 p s g actual pc als art q z Path Here Non Call Within];subst.
- assert(Diff:f<>strlit "charge_gas")by(intros ->;vm_compute in Name;discriminate).
exact(Ygh6 b(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfTU caller f args b ls rt Code(YbMg f Name)Diff Entry)
(entry_sok caller f args b ls rt Code Entry)Within Offset Value).
- pose proof(Yjv _ _ _ _ _ _ _ Path)as Site.
assert(Cs:code s=Yi)by exact(YN body(set_locals ls(dec_clock caller))Code p s Site).
pose proof(Yb6C caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(Ygh6 b(set_locals als(dec_clock s))u(params g)e value offset v
(YfTU s g actual b als art Cs Reach ltac:(congruence)Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YaCJ;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End Qc2b.

Module Qb32.
Import lemmas.
Import QU QaV Qbq Qam QcZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRa QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

Import Qb2G QAP QZ.
Import Qbgr QcIT Qc2b.
Theorem Ycv1 {F}
summary(caller:state 64 F)f args body ls rt ev off:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->(off=64 \/ off=192) ->summary(strlit "charge_gas")=true ->
let a:=(ev+n2w off)%w in scratchStart<=w2n a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yi5 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YJ site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->YaBX a s pc ls0) ->
YaBX a caller body ls.
Proof.
intros Code Name Entry Active Record Outside Charge a Above en Raw Bytes Called r t Run Flow.
refine(Yhv8 summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YaC2 caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(Yi5 e)as[offset|]eqn:Place.
* exact(YgE0 summary caller s f args body ls rt e e0 offset dst v ev off b entry
Code Name Entry Active Charge At Record Outside Place Address Value).
* apply YWe.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.


Import QCg QWu Qak QY QQ QUt QiG.
Local Opaque evaluate Yi.
Lemma YhYT {F}(s:state 64 F)args p ls rt ev off:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "charge_gas")args p ls rt ->
(off=64 \/off=192) ->YaBX(ev+n2w off)%w s p ls.
Proof.
intros M Fr E Entry[->| ->]r t Run Flow.
2:{ apply YbBi;refine(Ya2W s t args p ls rt r ev(proj1 M)E Entry Run Flow _ _ _).
all:intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;apply(f_equal w2n)in Eq;vm_compute in Eq;discriminate. }
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ destruct Entry as(vs & Args & Lookup & Tick).
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Decl Lookup)as ->.
apply YbBi;exact(f_equal(fun x=>fst x(ev+n2w 64)%w)
(Yafp(set_locals ls(dec_clock s))t tag payload(proj1 M)Run)). }
destruct Entry as(vs & Args & Look & Tick);pose proof(proj1 M)as C.
assert(D:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context[if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as[[amount]| |];try discriminate Ty;injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(A:Ya entry(strlit "amount")amount)by(change(FLOOKUP(FEMPTY |+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).

destruct(Yj entry ev 64)as[before]eqn:R.
assert(Access:memaddrs entry(ev+n2w 64)%w)by(apply(Yca _ _ _ M Fr);[lia|reflexivity]).
destruct(Y45 entry t ev before amount ret E A(YeC _ ev _ _ E Access R)Run)as(after & Out & Debit).
change(memory s(ev+n2w 64)%w=panSem.Word before)in R.
unfold YAw;rewrite Out,R;lia.
Qed.
End Qb32.

Module QbpQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRa QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

Import Qb2G QAP QZ.
Import Qbgr Qb32 QQ Qab QaV.
Definition Ya4D(ev a:word 64):Prop:=exists off,(off=64 \/off=192) /\ a=(ev+n2w off)%w.
Lemma YaGu {F} a(s:state 64 F)body ls:
YnE a s body ls ->YaBX a s body ls.
Proof. intros H r t E Flow;apply YbBi;exact(H r t E Flow). Qed.
Import QtL QCg QvK QbXk QlG Qd7 QeV Qeq Qap Qbw QbU Ql1 SiteEm QJ QN QT.

Import QFa.
Local Example buffer_read_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YcbE {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->YxO f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
mapped s ->YaBX a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits Map.

destruct Outside as(off & Handle & ->).
set(a:=(ev+n2w off)%w)in *.
destruct(decide(f=strlit "charge_gas"))as[->|Other].
{ exact(YhYT s args body ls rt ev off Map Record Active Entry Handle). }
apply YaGu.
unfold YxO in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(Yani s t f args body ls rt r Code Heap Entry Run a).
- apply(YEA s f args body ls rt a Code Entry).
exact(YbD4 s f args body ls rt scratchStart rs
(YqT _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YqT in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo3 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo2 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(YbVP s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ contradiction.
Qed.
End QbpQ.

Module Qca6.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qhn Qua QY0 QvK Qh7 QzU QGt Qnp Qpj QAP QFa QFI QtL Qap QG QJ Qao Qaf QN QT QQ.

Import QbpQ Qb32 Qbgr Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qaak QaVe.
Local Example batch1_call_check_lh:
forallb(fun r=>YQd isW1
(Qhn.bodyof r)(rootS r)YxO)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
YQd isW3
(Qhn.bodyof b2R)b2S YxO=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_lh r:In r closed ->Yoh r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YjbO input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
YaBX a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(Ycv1 isW1 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(Y67 isW1 wreq1 spT _[]scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(Ya20 r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ya21 r Batch)).
- exact(Yciy r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en
(rootS r)YxO b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YciA r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcbE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
Qed.

Theorem Yjb6 input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site b2R args ->
QJ.entry_call caller b2R args(Qhn.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
YaBX a caller(Qhn.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yoh b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller b2R args
(Qhn.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(Ycv1 isW3 caller b2R args _ ls rt ev off Code Name Entry
Active Record Which eq_refl Above _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qhn.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YbCx).
- exact(Yciu scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW3(Qhn.bodyof b2R)en
b2S YxO b be p s f actual(proj1 Map)
batch4_call_check_lh At Called Summary)as Standard.
pose proof(YBm caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Yciv scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcbE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
Qed.
End Qca6.

Module Qca7.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qua Qhn QvK Qh7 QGt Qnp Qpj ShaEffect RmdEffect QxL Qx4 QGH QeV Qd7 QAP QEh QFa QFI QtL Qap Ql5 QG QJ Qao Qaf QN QT QQ Qae Qad Ql1 SiteEm.

Import QbpQ Qb32 Qbgr Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qaaj QaVe Qbt1 Qbzl.
Local Definition omitted3_lh := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>YxO f || memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>YboY isW3
(Qhn.bodyof r)(rootS3 r)f(fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma batch3_helper_cases_lh f:isW3 f=true ->
YxO f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YqT in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YqT;exact Other.
- apply YqT in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->Yoh r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Yjb0 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
YaBX a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(Ycv1 isW3 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y67 isW3 wreq3 spT3 _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YbDq r Batch)b be de dv s dst v At Raw Address Value).
- exact(Ycir r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YbEg r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcbE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+ subst f;apply YaGu;intros o t Run Flow.
destruct(YcG s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(Ycit r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;apply YaGu;intros o t Run Flow.
destruct(YcG s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(Ycis r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(YbTn isW3(Qhn.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qca7.

Module Qca8.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qyq Qhn QvK Qh7 QGt Qnp Qpj QAP QFa QFI QtL Qap QbJJ QtW Qcr Qax Qaa QeV Qd7 QG QJ Qao Qaf QN QT QQ QaL Ql5 QbU Ql1 SiteEm.

Import QbpQ Qb32 Qbgr Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qaal QaVe Qbt1.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh(p:prog 64):bool:=match p with StoreByte _ _=>true|Store e _=>match Yi5 e with Some _=>true|_=>false end|_=>false end.
Local Example division_without_bytes_lh:
forallb(YaE byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=YxO f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>YQd isW1(Qhn.bodyof r)(rootS r)
signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_lh r:In r closed2 ->Yoh r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YjbU input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
YaBX a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(Ycv1 isW1 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(Y67 isW1 wreq1 spT _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(YbDp r Batch)).
- exact(Ycip r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en(rootS r)
signature_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YbEf r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcbE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+ apply bool_decide_spec in Div;subst f.
apply YaGu;apply(YEA s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(Yi5 de)as[offset|]eqn:Place.
-- assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(Yeh _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
cbn[byte_store_lh]in Impossible;rewrite Place in Impossible;discriminate.
-- apply YWe.
pose proof(Yciq r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(Yeh _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;apply YaGu;intros o t Run Flow.
destruct(YcG s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(Yij a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yij a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YcpC input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(Yij a(memory s a))Fits Own).
Qed.
End Qca8.

Module Qca9.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q7o Qhn Qua QvK Qh7 QB1 Qb20 Qnp QAP QEh QFa QFI QlG QtL Qap QG QJ Qao Qaf QN QT Qaa QQ Ql1 SiteEm.

Import QbpQ Qb32 Qbgr Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Q9U QaVe Qbt1 Qbzl QbGr.
Local Definition pairing_helper_lh f:=YxO f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>YQd isWB
(Qhn.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->Yoh r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Import QbJK.
Theorem Yjcc input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qhn.bodyof r)en p s ->
YJ p(strlit "fq12_inv")actual ->YeBY s actual body als art a) ->
YaBX a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(Yb1d input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qhn.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(Ycv1 isWB caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(Qhn.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(YbnK r Batch)Room(okH5 _ _)(sok5 _)(YbnJ)).
- exact(YbWh r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isWB(Qhn.bodyof r)en nSB
pairing_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YaGg r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YcbE s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
apply YaGu;intros flow out Run _.
exact(f_equal(fun m=>m a)(Yb1g input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(YaGg r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
apply YaGu;refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydi s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qca9.

Module Qcba.
Import QKo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qzo QDm Qhn Qua Qh7 QCj LinRel QAP QEh QFa QFI QlG QtL Qap QCg Qd7 QeV Qpl QGt Qvl Qzm QJ Qao Qaf QN QT QG QQ Ql1 SiteEm Qnp QU Qpj.

Import QbpQ Qb32 Qbgr Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qwc QaVe Qbt1 Qbzl QbGr QbJK.
Local Definition modular_helpers_lh f:=Ya4Q f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
YQd isWR(Qhn.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_lh:Yoh mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_lh:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma evaluated_nth_lh {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_lh {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YQT scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YbwC vs j 1%Z[]len AtL),YbwD in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_lh {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_lh {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(YNu _ _ Shape).
Qed.

Local Lemma entered_arguments_length_lh {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick)Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydi s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YaCp(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydi s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
refine(YaW7(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet_lh Enter Run Flow)as(ret & ->).
pose proof scratch_word_lh as Narrow.
destruct(YbbY(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Import QbXC.
Theorem Yjdh input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site mR args ->
QJ.entry_call caller mR args(Qhn.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
@YeJ8 HostMemory.HostMemory a ->
YaBX a caller(Qhn.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_lh Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(Ycv1 isWR caller mR args _ ls rt ev off Code modular_portable_lh Entry Active
Record Which eq_refl Above _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(Qhn.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YbCy)
retsR_sound rrelR_sound).
- exact(Yciw scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YRu isWR(Qhn.bodyof mR)en rS
modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(YbWi scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ apply YaGu;intros r out Run _;exact(Yani s out f actual bd als art r Cs Heap Enter Run a).
+ apply YqT in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(YBm caller mR args _ ls rt ev Code modular_portable_lh Entry Active
_ _ AtSite)as Current.
exact(YcbE s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)(path_mapped _ _ _ _ Map AtSite)).
* apply YaGu;exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply YaGu;exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply YaGu;exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply YaGu;apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(Ycix scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qcba.

Module Qb33.
Import Qo6.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QQs QaVe Qbt1 Qbzl QbGr QbJK QbXC.
Import Qbgr QbpQ Qca6 Qca7 Qca8 Qca9 Qcba.
Import QhN Qnp QaL QtL Qbv Qyb Qbe Qcv Qag Ql1 SiteEm Qbr QaV QJ Qaf QN QT Qcr Qao.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb Yoh(callees p))
(invariant_sites Yk6 YgL)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YivM {F}(en t:state 64 F)r(a:word 64):
code en=Yi ->
(forall site s f args body ls rt,
In site(invariant_sites Yk6 YgL) ->
reached YgL en site s ->YJ site f args ->
Yoh f=true ->QJ.entry_call s f args body ls rt ->
YaBX a s body ls) ->
evaluate(YgL,en)=(r,t) ->Yaf r ->
YAw t a<=YAw en a.
Proof.
intros Code Calls Run Flow.
set(P:=fun s:state 64 F=>YAw s a<=YAw en a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P,YAw;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:YdX YgL en P YgL).
{ refine(Ych0 YgL en P Same Yk6 YdMQ
YgL complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(Ydf _(@YgZ F)p Pure s u o
(YN _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:Yoh f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
refine(N.le_trans _ _ _ _ Prior).
exact(Calls site s f args body ls rt Member At Here Portable Entry o u Eval Out). }
exact(Keep en r t(reached_root _ _) (N.le_refl _)Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:
forallb(fun f=>memb f dispatch_cases_lh)YaYa=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_lh f:Yoh f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yoh;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YqT _ _(proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_lh:Yme(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_lh input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem YeAD input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args YgL ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Ya4D ev a ->
let en:=set_locals ls(dec_clock caller)in

evaluate(YgL,en)=(r,t) ->Yaf r ->
YAw t a<=YAw caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YgL en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(YivM en t r a Code)as Frame.
refine(Frame _ Run Flow).
intros p s f actual bd als art _ At Called Name Enter.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 active_writer_table)YgL en
p s Code Preserve At));exact Active. }
pose proof(YN YgL en Code p s At)as Cs.
pose proof(Qcr.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YjbO input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YjbU input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yjb0 input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yjb6 input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(Yjcc input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(Yb1n input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yjdh input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside(YZQ _ Above)).
Qed.
End Qb33.

Module Qbw5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb33 QblG Qax5 QakG Qbgr QY QT Qah Qcr Qj7 QZ Qap Qko QaE Qaj QaV QQ QbZ Qab Qai QhN QaZ2 QdW Q07 Qaf Qao QJ Qac QXv Qaa QN QG Qbh QgS QlK.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import lemmas.

Local Opaque evaluate Yi guestAst.
Theorem Yj4a input ctxt s0 k p z outcome child floor a lower :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst = Some s0 ->
let start := set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child -> YG child -> YgE p child floor ->
scratchStart <= w2n floor -> w2n floor < w2n child -> scratchStart <= w2n a ->
(w2n a <= w2n floor \/ w2n child <= w2n a) ->
evaluate(prologue,p) = (outcome,z) -> Yaf outcome -> lower <= clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->
YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) -> Yaf r -> lower <= clock y ->
forall w, (w=a \/ w2n floor < w2n w) -> memory y w = memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) -> Yaf r -> lower <= clock y ->
YAw y a <= YAw x a) ->
YAw z a <= YAw p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code : code start = Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter : forall site x args,reached prologue p site x ->
YJ site(strlit "emit_transfer_log")args -> YgE x child floor).
{ intros site x args At Call.
apply(YtZ p x child floor Record Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(Yb7c p z(fun t=>YAw t a<=YAw p a)lower outcome(YN _ _ Code _ _ Root)Run Flow Clock).
- intros u t E Prior;unfold YAw;rewrite(f_equal fst E:memory t=memory u);exact Prior.
- reflexivity.
- intros site f args x b ls rt r y Writer Call At Entry Eval Good Time Prior.
refine(N.le_trans _ _ _ _ Prior).
destruct(Y1u f Writer)as[->|[->| ->]].
+ apply YbBi;exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
+ exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
+ apply YbBi;exact(YgzE input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkvZ input ctxt s0 k lower(s t:S)child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->
YD s child ->YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj s child 112=panSem.Word msg ->YxK s child cr msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->
spendable z child<=spendable en child.
Proof.
intros D U Pairs Time R Ev Fr Lo Gap Ptr Q Run en z r Rp Frame Body Flow.
assert(M:mapped s).
{ refine(path_mapped _ _ _ _ _ R).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)). }
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(B:forall i,i=64 \/i=192 ->Ybh z child i<=Ybh en child i).
{ intros i Which.
set(a:=(child+n2w i)%w).
assert(Band:w2n child<=w2n a)by(unfold a;rewrite Yq by lia;lia).
pose proof(Ya4 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YN _ _(proj1 M)_ _ Rp).
assert(Even:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(Yj4a input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above(or_intror Band)Body Flow ltac:(lia)_ _).
- change(YgE(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(YYs input ctxt s0 k lower s en cr child msg D U Pairs R
ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=YgL)by(rewrite(Qcr.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YeAD input ctxt s0 k site y args ls rt child a o v D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above(ex_intro _ i(conj Which eq_refl))Eval Good). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qbw5.

Module QaRX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaIv QblG Qbw5 Qax5 QakG QY QT Qah Qcr QeO Qel QfF Qce Qj7 QZ QbF Qap QaE Qtu QbK QaV QQ QbZ Qo6 Qab Qai QhN QrU QdW Qaf QJ Qac Qaa QN QG Qbh QgS QlK Qaer QmS QwQ QhH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ybh9 input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yj s ev 112=panSem.Word msg ->YxK s ev rec msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev /\
(forall a,w2n rec<=w2n a ->(w2n a<=w2n rec+103 \/w2n ev<=w2n a) ->Yaoo ev a ->Yen ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YRV _ _ _(proj1 Ms)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }

assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\
spendable before ev<=spendable z ev /\
forall a,Yen ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez & Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybh,Yj;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(Ynl st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+ change(spendable(Yl before)ev<=spendable(Yl z)ev).
rewrite Res,<-Hst;exact(Ycmk st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+ intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Eb & Debit & Kb).
destruct(YIT _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_ & H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(P:Yj en ev 112=panSem.Word msg)by(unfold Yj;rewrite Mem;exact Ptr).
assert(Ee:YD en ev)by(unfold YD;now rewrite Glo).
unfold YD;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(YkvZ input ctxt s0 k lower s t ev rec msg ret D U Pairs Time Rs Act Fr Rlow Gap Ptr Mode Run en z rr Site Entry B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+ unfold spendable,Ybh,Yj;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+ transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(Yl s)ev);rewrite <-Entry;exact Z.
- intros a Low Band Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away),<-Mem.
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Run B)as T.
assert(Floor:w2n(rec+n2w 103)%w=w2n rec+103)by(rewrite Yq by(pose proof(w2n_lt ev);lia);reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z rr ev(rec+n2w 103)%w a lower D
Ren Ee Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)B Flow ltac:(lia)_ _).
+ change(YgE(Yl en)ev(rec+n2w 103)%w);rewrite Entry;exact(proj2(proj2 Mode)).
+ intros site x args b ls rt o y At Call Enter Eval Good _ w Later.
exact(YYs input ctxt s0 k lower s en rec ev msg D U Pairs Rs
ltac:(rewrite Run;exact Time)Act Fr Ptr Rlow Mode Site Entry w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Enter o y Eval Good).
+ intros site y args b ls rt o v AtY Call Enter Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)AtY));exact Ee. }
assert(Cy:code y=Yi)by exact(YN _ _ C _ _ AtY).
assert(Target:b=YgL)by(rewrite(Qcr.entry_body y _ _ _ _ _ Cy Enter);reflexivity).
subst b.
exact(YeAE input ctxt s0 k site y args ls rt ev a o v D
(Qaa.Yn _ _ _ _ _ _ Ren AtY)Call Enter Ay Fr Above Out(YZQ a Above)Eval Good).
Qed.
End QaRX.

Module Qa1a.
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
Import QhC QRE QayA QakG QeD QAs QY QT Qbg Qvz QJ QN Qj3 Qad Qbo Qbl Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YbYr(s en:S)m:
Y7 s ->reached Ybm s(Yh guestFn_start_child)en ->
transfer_arguments s en m ->globals en=globals s |+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<scratchStart ->memory en a=memory s a) ->
Yzd s ->YbwZ en m.
Proof.
intros(hp & fp & sp & (Hp & _) & _ & Limit & _ & _ & _ & Al & _)At Args G Old Rows.
apply NNPP;intro Miss.
refine(Ybhn s en en m hp _ _(fun i I=>eq_refl)Args Miss Rows).
- constructor.
+ exact Hp.
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Hp.
+ exact Al.
+ exact(conj(N.le_refl _)Limit).
+ rewrite G,FLOOKUP_UPDATE;reflexivity.
+ rewrite G,FLOOKUP_UPDATE;reflexivity.
+ exact(YbN _ _ _ _ At).
+ exact(reached_byte_order _ _ _ _ At).
+ intros;apply Old;lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YeKZ(s en:S)m hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
Yj en m 16=Yj s m 16 ->Yj en m 32=Yj s m 32 ->
YbwZ s m ->YbwZ en m.
Proof.
intros Frame J L16 L32(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(R & Ix & Fld & Links) & Log & From & To & A & B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(YrL s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yb2 s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxg s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,L16,L32;exact(conj Log(conj From(conj To(conj(Lift sender A) (Lift recipient B))))).
Qed.
End Qa1a.

Module Qbw6.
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
Import Qdr QY Qgg QT QU QcW QaJ QaF Qak QQ QJ QbWP Qag Qmh QbME QN Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem YiKb {F} root(start:state 64 F)fields(s t:state 64 F)rec ret :
reached root start(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104 /\ exists w,Ya s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,
reached root start(Yh guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
(forall a,~YHY rec a ->memory entry a=memory s a) /\ YdbE fields s entry rec /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final.
Proof.
revert s;induction fields as[|[off key]rest IH];intros s Path M Rec Keys E;pose proof(proj1 M)as C.
- destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & u & [= <-] & L & Call & End).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by exact(Ye1L _ _ _ _ _ _ E).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[eapply reached_child;[eapply reached_child;[exact Path|apply seq_left_run]|eapply(called_run _ _ _ _ _ _ One);exists[];auto]|];split;[exact M|];split;[reflexivity|split;[intros;reflexivity|split;[intros slot H;reflexivity|auto]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound & w & W).
destruct(YcM _ _ _ _ _ _ E)as(u & Put & Tail).
destruct(YbE s u _(Var Local key)_ w(Ydy _ _ _ _ Rec)W Put)as(_ & Cell & Other).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
destruct(IH u(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Put)) (YP _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))
as(entry & last & out & At & Code & Cur & Keep & Fields & Start & End).
+ intros i k H;destruct(Keys i k(or_intror H))as(R & x & X);split;[exact R|exists x;unfold Ya;rewrite Lu;exact X].
+ exact Tail.
+ exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split;[|split;[|auto]]].
{ intros a A;rewrite Keep by exact A;apply Other;intro Eq;apply A;exists off;auto. }
intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
* intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
* destruct(N.eqb_spec off slot)as[->|Diff].
-- intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as <-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(Ydg rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence.
Qed.
Theorem Yc6b {F} root(start s t:state 64 F)rec parent prev kind msg sp fp ret:
reached root start Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiq s rec parent prev kind msg ->
Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\(forall a,~YHY rec a ->memory entry a=memory s a) /\Yiq entry rec parent prev kind msg /\
Yj entry rec 48=panSem.Word sp /\Yj entry rec 56=panSem.Word fp /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Link W SavedFp Keys E;pose proof(proj1 Map)as C;unfold Ymh in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YbjY in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_ && _)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _ <=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) && bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YHX,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YHX ->off<104 /\ exists x,Ya u key x).
{
intros off key In;cbn[YHX List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,Ya _ ?k _ =>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume YHX)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity. }
destruct(YiKb root start YHX u last rec ret Here Map Rec Ks Tail)as(entry & final & out & At & Me & Ge & Keep & Fields & Start & End).
exists entry,final,out;split;[exact At|];split;[exact Me|split;[exact Ge|split;[exact Keep|split]]].
- destruct Link as(P & V & K & M).
assert(NoStore:forall i,List.In i[0;8;16;40] ->Yj entry rec i=Yj u rec i).
{ intros i[<-|[<-|[<-|[<-|[] ]]]];lazymatch goal with |-Yj _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Zero:memory entry rec=memory u rec)by(pose proof(NoStore 0 ltac:(cbn;auto))as Z;unfold Yj in Z;rewrite(proj1 WORD_ADD_0)in Z;exact Z).
unfold Yiq;rewrite Zero,!NoStore by(cbn;auto);repeat split;assumption.
- split;[|split;[|exact(conj Start End)]].
+ apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W.
+ apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact SavedFp.
Qed.
End Qbw6.

Module QbPa.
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
Import Qbw6 Qdr Qks Qwn QY Qgg QT Qa2 QU QcK QcW QZ QafM QbF Qap QaE QbK Qa0 QagX QQ QZK QgB QoL QBe QJ Qag QiX Qj4 QN Qmo Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Parameters.
Local Opaque guestAst.
Import QiP Qah Qov QVc Qdd Qj7 Qko QxG QyW Qbg Qbo Qad Qao QsY QaL.
Definition YjR0 {F}(s head:state 64 F)child rec:Prop:=
(exists hp,table_heap_frame s head hp hp) /\
FLOOKUP(globals head)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") /\
YdS(w2n rec)(globals head) /\YgE head child(rec+n2w 103)%w.

Theorem Ygt9 {F} root(start s t:state 64 F)parent prev msg fp gas bank ret:
reached root start(Yh guestFn_start_child)s -> mapped s ->Y7 s ->Ybd s ->
YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->
YiE s Yfw ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord msg) ->
w2n fp<=w2n msg ->w2n msg+176<=w2n prev ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists head last out child rec,
reached root start(Yh guestFn_frame_start)head /\mapped head /\Ybd head /\
YD head child /\FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\
YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\w2n child+280<=w2n msg /\
Yiq head rec parent prev(n2w 1)msg /\Yj head child 112=panSem.Word msg /\
Yj head child 32=panSem.Word(n2w 0) /\Yj head child 64=panSem.Word gas /\
Yj head child 192=panSem.Word(n2w 0) /\
(forall a,w2n msg<=w2n a ->memory head a=memory s a) /\
YjR0 s head child rec /\

evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last.
Proof.
intros Path Ms A Empty Ev Cur Cm0 K0 Keys0 Fp Sp Order Below BodyGas BodyBank E.
destruct(YgvG root start s t msg ret Path Cm0 K0 Keys0 E)
as(fin & Site & Run & Time & Data & Cm & K & Keys).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.

change(evaluate(Seq(discard "frame_open" Y1y)Ymh,u)=(Some(panSem.Return ret),fin))in Run.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & b & ls & sh & value & opened & Args & Lookup & Open & After).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Open)as Fall.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Fall))as Ready.
pose proof(evaluate_clock _ _ _ _ Fall)as Earlier.
cbn[Y1y extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Lookup;change(code u)with(code s)in Lookup;rewrite(proj1 Ms),YavO in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Open with evaluate(_,?x)=_=>set(entry:=x)in * end.
lazymatch type of After with evaluate(_,?x)=_=>set(ready:=x)in * end.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt prev);lia).
pose proof(Ybo entry msg 120)as L.
pose proof(YFz entry opened parent msg fp msg _ value Ms Ev eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Open)as Fit.
assert(C:YpE entry)by(exists prev;exact Cur).
pose proof(YFR entry opened _ Ms A Open Logic.I)as Arena.
destruct(YSh entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit Open Arena)
as(child & rec & -> & Act & Current & Bottom & Gap & _).
destruct(YcRb entry opened parent(n2w 1)msg _ Ms A Ev C eq_refl eq_refl Open)as(ch & [= <-] & _ & Fr & Zero & _).
destruct(Ycnq entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Ev C eq_refl eq_refl Fp Sp Order(N.le_refl _)Room L Fit BodyGas BodyBank Open)
as(ch & Far & [= <-] & _ & Top & Ptr & Charge & _).
destruct(YcRc entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit BodyGas BodyBank Open)
as(ch & [= <-] & _ & _ & _ & Spill).
destruct(Y09 entry opened parent prev(n2w 1)msg _(proj1 Ms)Ev Cur eq_refl eq_refl Open)
as(c & r & [= <-] & _ & Cr & Link).
rewrite Current in Cr;injection Cr as <-.
destruct(Keys(strlit "child_mark")ltac:(cbn[Yfw List.In List.map];intuition))as(mark & Mark).
destruct(Keys(strlit "child_mem_mark")ltac:(cbn[Yfw List.In List.map];intuition))as(mem & Mem).
destruct(Yc6b root start ready fin rec parent prev(n2w 1)msg mark mem ret Ready(YP _ _ _ _ Open Ms)Current Link Mark Mem Keys After)
as(head & last & out & At & Mh & Gl & Keep & Saved & _ & _ & Start & End).
assert(H:forall a,w2n child<=w2n a ->memory head a=memory opened a).
{ intros a I;apply Keep;intros(i & B & ->);rewrite Yq in I by lia;lia. }
assert(Fields:forall i,i<280 ->Yj head child i=Yj opened child i).
{ intros i I;apply H;rewrite Yq by lia;lia. }
exists head,last,out,child,rec.
split;[exact At|split;[exact Mh|split]].
- unfold Ybd;rewrite Gl;exact(YsF _ entry _ _(strlit "evm_empty")Empty Open).
- unfold YD;rewrite Gl.
split;[exact Act|split;[exact Current|split;[exact Fr|split;[exact Bottom|split;[exact Gap|split;[exact Top|split;[exact Saved|]]]]]]].
rewrite !Fields by lia.
split;[exact Ptr|split;[exact Zero|split;[exact Charge|split;[exact Spill|split]]]].
+ intros a B;rewrite H by lia;exact(Far Empty a B).
+ split;[|exact(conj Start(eq_trans Data End))].
destruct A as(hp & f & sp & (Hp & Fp1 & Sp1) & Ord).
unfold Yzw in Fp;unfold scratch_key in Sp.
rewrite Fp in Fp1;injection Fp1 as <-;rewrite Sp in Sp1;injection Sp1 as <-.
assert(PtrA:YaL entry hp fp msg)by(exact(conj Hp(conj Fp Sp))).
destruct(YTy entry opened parent(n2w 1)msg hp fp msg _ Ms Empty PtrA Ord
(or_intror(N.le_refl _))Room Fit Ev C eq_refl eq_refl Open)as(Ho & Heap & _).
assert(Gentry:globals head=globals opened)by exact Gl.
assert(Kept:forall key,List.In key Yxv ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[Check Key].
rewrite Gentry,(Yao key _ Check(Yh guestFn_frame_open,entry) (proj1 Ms)Key _ _ Open);reflexivity. }
split.
* exists hp;constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
-- exact(conj(N.le_refl _)(proj1(proj2 Ord))).
-- exact(Kept _(or_intror(or_introl eq_refl))).
-- exact(Kept _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Mh),(proj2 Ms).
-- exact(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))).
-- intros a Early;assert(Low:w2n a<scratchStart)by(destruct Ord as(_ & Lim & _);lia).
rewrite Keep;[exact(Heap a Low)|intros(i & I & ->);rewrite Yq in Low by lia;lia].
* split.
-- assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check entry opened _(proj1 Ms)Open);reflexivity.
-- split.
++ destruct(YajI entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order
(or_intror(N.le_refl _))Room L Fit Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Current in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto.
++ destruct(YagO entry opened parent(n2w 1)msg fp msg(ValWord child)Ms Ev C eq_refl eq_refl Fp Sp
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Order ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Current in Cur3;injection Cur3 as <-.
apply(YtZ opened head child _ Fr Fo);intros cell Later.
apply Keep;intros(i & I & ->);rewrite !Yq in Later by lia;lia.
Qed.
End QbPa.

Module Qcbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDE QatA QaPf QY QT Qah Qa2 QeO Qel QfF Qce Qj7 QbF Qap Qf7 Qak QaE QaNn QbK QaV Qbr QQ Qo6 QqM Qab QhN QaVe Q8t QdW Q07 QVj Q06 QkT Qaf QJ Qbv Qac Qag Qd1 Qaa QN QG Qaer QmS QwQ QhH Qad Qam.
Import Qb33 Qbgr QbpQ QZ QgS Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YjdE input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)YjT mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->Ya4D ev a ->
evaluate(YjT,mid)=(r,last) ->YaU r ->
YAw last a<=YAw mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\YAw s a<=YAw mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P,YAw;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:YdX YjT mid P YjT).
{ refine(YxF _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf6 _ Yanq p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(Yanq _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(YgL,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args YgL ls rt)by(exists vs;auto).
split.
* pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Yme(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
* refine(N.le_trans _ _ _(YeAD input ctxt initial k p s args ls rt ev a rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside Body Good)_).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active(N.le_refl _))Run Flow)).
Qed.

Theorem YjdK input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YG ev ->
scratchStart<=w2n a ->Ya4D ev a ->
Yj en ev 112=panSem.Word msg ->YiL en msg ->
evaluate(prologue,en)=(r,t) ->Yaf r ->YAw t a<=YAw en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YaJD en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ unfold YAw;rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yaor en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(YUX en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yug YjT)(YBV en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)YjT mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
unfold YAw;rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).

rewrite <- (f_equal fst Same:memory mid=memory en).
exact(YjdE input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch ltac:(destruct r;exact Flow || contradiction)).
Qed.

Theorem YgJX input ctxt initial k en ev msg r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YG ev ->
Yj en ev 112=panSem.Word msg ->YiL en msg ->
evaluate(prologue,en)=(r,t) ->Yaf r ->spendable t ev<=spendable en ev.
Proof.
intros D Site Active Record Ptr Quiet Run Flow.
assert(B:forall i,i=64 \/i=192 ->Ybh t ev i<=Ybh en ev i).
{ intros i Which.
assert(Above:scratchStart<=w2n(ev+n2w i)%w).
{ pose proof Record as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite Yq by(destruct Which as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YjdK input ctxt initial k en ev msg _ r t D Site Active Record Above
(ex_intro _ i(conj Which eq_refl))Ptr Quiet Run Flow). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qcbb.

Module QbPb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDE QatA QaPf QY QT Qah Qa2 QeO Qel QfF Qce Qj7 QbF Qap Qf7 Qak QaE QaNn QbK QaV Qbr QQ Qo6 QqM Qab QhN QaVe Q8t QdW Q07 QVj Q06 QkT Qaf QJ Qbv Qac Qag Qd1 Qaa QN QG Qaer QmS QwQ QhH Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qcbb QaIv QZ QgS Qbh QtT QrU QagX.
Theorem YgJ5 input ctxt s0 k s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yj s ev 112=panSem.Word msg ->YiL s msg ->w2n msg+176<=dimword 64 ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev /\
(forall a,scratchStart<=w2n a ->Yaoo ev a ->Yen ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Quiet Room Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YRV _ _ _(proj1 Ms)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }

assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\
spendable before ev<=spendable z ev /\
forall a,Yen ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez & Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybh,Yj;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(Ynl st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+ change(spendable(Yl before)ev<=spendable(Yl z)ev).
rewrite Res,<-Hst;exact(Ycmk st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+ intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Eb & Debit & Kb).
destruct(YIT _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_ & H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(Q:YiL en msg)by(exact(Ycw7 s en msg Room(f_equal memaddrs Entry)ltac:(intros;now rewrite Mem)Quiet)).
assert(P:Yj en ev 112=panSem.Word msg)by(unfold Yj;rewrite Mem;exact Ptr).
assert(Ee:YD en ev)by(unfold YD;now rewrite Glo).
unfold YD;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(YgJX input ctxt s0 k en ev msg rr z D Ren Ee Fr P Q B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+ unfold spendable,Ybh,Yj;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+ transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(Yl s)ev);rewrite <-Entry;exact Z.
- intros a Above Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away).
rewrite(Yga1 input ctxt s0 k en ev msg a rr z D Ren Ee Fr Above Out P Q B Flow),Mem;reflexivity.
Qed.
End QbPb.

Module Qa7b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QasW QXH QWp QSD QbG3 QaVq Qvg Qas QY Qgg QT QU Qgw Qb8 Qan Qga Qap QaE Qgx QbQ Qaj QaD Qkl QQ Qa6 Qab Qai QkT QfO QJ Qac Qaa QN QG QgS Qaz Qaw.
Import QaRX QakG Qa1a QbZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Import QbPa QbPb QagX QcW QZ QbK Qel Qbh QrU.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YaTT input ctxt s0 k(s en fin:S)value ev rec m fp bank gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YG ev ->w2n rec+104<=w2n ev ->Y7 en ->
reached QG.entry_call start(Yh guestFn_start_child)en ->
evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return value),fin) ->
Ya en(strlit "cm")m ->Ya en(strlit "kind")(n2w 1) ->YiE en Yfw ->
YD en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->
Yj en m 40=panSem.Word gas ->Yj en m 48=panSem.Word bank ->
(YiL en m \/ (YbwZ en m /\ exists lower,
YC QG.entry_call start lower /\YB QG.entry_call start lower /\lower<=clock fin)) ->
YdV s en ev rec ->Ydp en ev ->spendable en ev+w2n gas+2<=spendable s ev ->YlF s fin ev rec.
Proof.
intros D start M Fr Gap Arena Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Mode Obs Len Credit.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D Reach ltac:(cbn;auto))as Empty.
destruct(Ygt9(Yh guestFn_start_child)en en fin ev rec m fp gas bank value(reached_root _ _)Me Arena Empty Ev Cur Cm Kind Keys Fp Sp Fits Below Gas Bank Child)
as(head & last & out & c & r & LocalSite & Mh & Em & Act & R & Fc & Base & Sep & EndC & Link & Msg & Zero & G & Spill & High & Frame & Run & End).
pose proof(Yn _ _ _ _ _ _ Reach LocalSite)as Site.
assert(Room:w2n m+176<=dimword 64)by(pose proof(w2n_lt rec);lia).
assert(Result:YD last c /\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\
spendable last c<=spendable head c /\
(forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->Yaoo c a ->Yen c r a ->memory last a=memory head a)).
{ destruct Mode as[Quiet|(Rows & lower & U & P & Time)].
- assert(Q:YiL head m)by(exact(Ycw7 en head m Room(eq_trans(proj2 Mh)(eq_sym(proj2 Me)))High Quiet)).
destruct(YgJ5 input ctxt s0 k head last c r out m D M Site Em Act R Fc Sep Base Msg Q Room Run)
as(Al & Cl & Paid & Protect).
refine(conj Al(conj Cl(conj Paid _)));intros a A _;apply Protect;lia.
- destruct Frame as((hp & Heap) & J & SO & Fresh).
assert(Q:YxK head c r m).
{ refine(conj _(conj SO Fresh));refine(YeKZ en head m hp Heap J _ _ Rows);
unfold Yj;apply High;rewrite Yq by lia;lia. }
exact(Ybh9 input ctxt s0 k lower head last c r out m D M Site Em Act R Fc Sep Base Msg Q U P
(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ LocalSite Child Run))Run). }
destruct Result as(Al & Cl & Paid & Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->
a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite Yq by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280 /\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+ rewrite Eq,Yq in L by lia;lia.
+ rewrite Eq,Yq in H by lia;lia.
+ apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite Yq in B by lia;lia]. }
assert(Fields:forall i,i<280 ->Yj fin ev i=Yj en ev i).
{ intros i I;apply Above;rewrite Yq by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i & Small & ->)|Hi] & _);[rewrite Yq by lia;lia|lia].
- split;[apply(Yrs en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,(n2w 1),m.
unfold YD;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[discriminate|]]]]]].
split.
+ assert(K:forall i,i<104 ->i<>32 ->Yj fin r i=Yj head r i).
{ intros i I Ne;apply Ext;[rewrite Yq by lia;lia|left;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Yiq;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
+ split.
* apply Ycnz;unfold Yj;rewrite Ext;[exact Zero|rewrite Yq by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
* assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,Ybh;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,Ybh,Yj;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
assert(Total:spendable head c=w2n gas)by(unfold spendable,Ybh;rewrite G,Spill;change(w2n gas+0=w2n gas);lia).
lia.
Qed.
End Qa7b.

Module QdxA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QasW QXH QWp QSD QbG3 QaVq Qvg Qas QY Qgg QT QU Qgw Qb8 Qan Qga Qap QaE Qgx QbQ Qaj QaD Qkl QQ Qa6 Qab Qai QkT QfO QJ Qac Qaa QN QG QgS Qaz Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YkgN input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=Yaz op in let body:=Yh f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=244 \/op=250) ->
Yl h=Yl s ->
evaluate(body,h)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Ydp s ev ->

(forall en fin value m fp bank gas,
reached main sys(Yh guestFn_start_child)en ->
evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return value),fin) ->
Ya en(strlit "cm")m ->Ya en(strlit "kind")(n2w 1) ->YiE en Yfw ->
YD en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->
Yj en m 40=panSem.Word gas ->Yj en m 48=panSem.Word bank ->
YiL en m ->
YdV s en ev rec ->Ydp en ev ->spendable en ev+w2n gas+2<=spendable s ev ->YlF s fin ev rec) ->

YlF s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Start.
refine(Ykgq s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(Yn _ _ _ _ _ _ Hit Path)as At.
pose proof(Yn _ _ _ _ _ _ Sys At)as Reach.
pose proof(YvP input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(YwH _ _ _ _ At)))as Ga.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaOe s en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)
as(u & fin & value & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor & Fits & Below & Gas & Bank & Transfer & _ & _ & _ & Seen & Al & Paid).
change(YlF s(Yl mid)ev rec);rewrite Same.
exact(Start u fin value m fp bank gas(Yn _ _ _ _ _ _ At Site)Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(Transfer Quiet)Seen Al Paid).
Qed.
End Loss.
End QdxA.

Module QdxB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QasW QXH QWp QSD QbG3 QaVq Qvg Qas QY Qgg QT QU Qgw Qb8 Qan Qga Qap QaE Qgx QbQ Qaj QaD Qkl QQ Qa6 Qab Qai QkT QfO QJ Qac Qaa QN QG QgS Qaz Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qa7a Qa7b QdxA.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem priced_return input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=Yaz op in let body:=Yh f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=244 \/op=250) ->
Yl h=Yl s ->
evaluate(body,h)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Ydp s ev ->

YlF s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
refine(YkgN s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en fin value m fp bank gas Site.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Reach.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YaMZ input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(YwH _ _ _ _ Site)))as Ga.
intros Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Quiet.
exact(YaTT input ctxt s0 k s en fin value ev rec m fp bank gas D M Fr Gap Ga Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl Quiet)).
Qed.
End Loss.
End QdxB.

Module Qcbc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QasW QWp QSD Qc13 Qc17 Qca5 Qbgk Qa9O Qvg Qas QT QU Qgw Qb8 Qan Qga Qap Qgx QbQ Qaj QaD Qkl QQ Qa6 Qai QoB QJ Qac Qaa QN QG QgS Qaz Qj3 Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import QbeM QavU QXH QfO QkZ.
Import Qdxz QdxB.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Ykgw input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=Yaz op in let body:=Yh f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=244 \/op=250) ->
Yl h=Yl s ->
evaluate(body,h)=(ret,t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Ydp s ev ->


match ret with
| Some(panSem.Return _) =>YlF s t ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->YqH s t ev rec
| _ =>True
end.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- exact(priced_return s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t value ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len).
- intros ->.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ya7H s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.

assert(W:Yb60 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(YgJW s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec
Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(YglA input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap). }
refine(YdOy start s h t op ev rec err Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run _ _ _).
2:{ intros en Site.
pose proof(Yn _ _ _ _ _ _ Hit Site)as R.
exact(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys R)
(N.le_trans _ _ _ Time(YwH _ _ _ _ R))). }
{ intros x Path.
destruct(YgGC s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)
as(_ & Fee & View).
split;[exact(View Len)|lia]. }

exact(Ykgd s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t err Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Len).
Qed.
End Loss.
End Qcbc.

Module QdxC.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qbe Qazp QyJ QbKb QR9 QbTe Qci Qadi Qxq QT Qap Qak QaE Qgx QaM QQ Qab Qao QJ Qa8 Qaa QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Lemma YkKj {F} target(o:state 64 F) (u next:state 64 F)q ev(rec:word 64):
mapped next ->YG ev ->w2n rec+104<=w2n ev ->YD next ev ->Ylv o ev rec next ->
caller_path YbU target u
(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next ->
exists x,reached(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next q x /\
caller_path YbU target u q x /\Ylv o ev rec x.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YaDH,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
refine(YapP YaDH st last o ev rec None _ _ Fr Gap View E Logic.I);
[vm_compute;reflexivity|exact Mnext]
end.
Qed.

Definition Yk7j {F} op(h o:state 64 F)ev rec:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(Yey op)h ->sender_site site=true ->
YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Ylv o ev rec x ->Ylv o ev rec z.

Lemma YlIN {F} op(h next u o:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->
Yk7j op h o ev rec ->
reached(Yh(Yaz op))h(Y2F op)next ->
Ylv o ev rec next ->caller_path YbU target u(Y2F op)next ->
Ylv o ev rec u.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(YdWb op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(YkKj _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x & Site & Tail & Len).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YdV9 _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YdWa _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run Len)as Same.
destruct(YfW _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlG _ _ _ _ At)C)).
pose proof(Ydf _(YbP 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
exact(YGW o z u ev rec(eq_trans(eq_sym Data)Back)Same).
Qed.
End QdxC.

Module QbYw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe Qkh Q7M QDj QbJ8 QJ3 Qaf6 QWp QarQ QSD Qbua QR9 QUK Qvg Qas Qxq QT QU Qkb Qfq Qb8 Qan QZ Qap Qap0 Qbu QaE Qgx Qaj Qnl QaD Qhk QhE Qkl QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW Qac Qag Qaa QN QbCZ QkW QG Qam Qaw Qae.
Import QeD Qaw8 QblJ Qa9H QOR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Lemma YiUg input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(before_mark YbU(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(Ycz x ev rec St)as Low.

intros a Bound.
exact(YaYD input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.

Theorem Yewn input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
destruct(Y4R input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R & High).
intros q Hq;apply High;lia.
Qed.

Theorem YjSY input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YaXu input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
intros q Hq;apply High;lia.
Qed.

Theorem YhAh input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(YjSY input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
intros q Hq;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(Mid q Hq)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yd3T input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(YbwX bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter
(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(Y8T input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_ & New & High).
exact(conj New High). }
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Yewn input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+ exact(Yc04 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(YhAh input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End QbYw.

Module QbTw.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb30 QcF0 QaM QaC QJ Qac QN.
Open Scope N_scope.

Fixpoint value_straight(allow:mlstring->bool) (p:prog 64):bool:=
match p with
| panLang.Skip|Assign Local _ _=>true
| DecCall _ _ f _ q=>allow f && value_straight allow q
| Seq a b|If _ a b=>value_straight allow a && value_straight allow b
| Call(Some(None,None))f _=>allow f
| _=>false end.
Fixpoint value_prefix(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=
if mark p then true else match p with
| Dec _ _ _ q=>value_prefix mark allow q
| Seq a b=>value_straight allow a && value_prefix mark allow b
| DecCall _ _ f _ q=>allow f && value_prefix mark allow q
| _=>false end.
Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Local Opaque evaluate Yi.
Lemma Yfhi root(start:state 64 F)allow
(env:forall f,allow f=true ->Ycwi P root start f)
p:value_straight allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn[value_straight];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;trivial.
- destruct v;try discriminate.
intros _ s t R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
injection E as <-;eapply(Data s);[reflexivity|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
intro Ps;
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u(set_locals(locals s)u)eq_refl(env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
- intros H initial t R E Ps;apply Bool.andb_true_iff in H as[A B].
destruct(YgsV _ _ _ _ _ _ _ E)as(body & ls & rt & val & z & last & Enter & Run & Child & Tail & ->).
refine(Data last(QaC.YcP initial last m)eq_refl(IHp B _ _(reached_child _ _ _ _ _ _ R Child)Tail _)).
refine(Data z(set_var m val(set_locals(locals initial)z))eq_refl(env _ A _ initial _ body ls rt z val _ R Ps Enter Run));split;reflexivity.
Qed.

Lemma value_prefix_sound root(start:state 64 F)allow
(env:forall f,allow f=true ->Ycwi P root start f)mark target u p s:
caller_path mark target u p s -> value_prefix mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn[value_prefix]in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply(Data s);[reflexivity|exact Ps]].
- cbn[value_prefix]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply Yfhi;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn[value_prefix]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply(Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End QbTw.

Module QbDq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp QDj QaDU QaeS QEj Qaf6 QWp QarQ QSD QPW QbzZ QaAU QUK QWK QaAo Qa69 QbTw QsI Qas Qxq QHj QY QT Qb8 Qga QZ Qap Qbu Qgx QaD QaV QTs QatO QdN QaM QxX QQ Qab Q3J Qao QJ Qac Qag QN Qbh QgS QahO QPh Qam Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Ycdu(h:S)f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->
Live ev rec(ev+n2w 112)%w x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec(ev+n2w 112)%w z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Definition YbAM(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f))
(List.map strlit["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of";"charge_state_gas";"is_account_alive"]).



Lemma YhmB h f0 ev rec target x u p:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycdu h f0 ev rec ->
reached(before_mark YbU(Yh f0))h p x ->
caller_path YsJ target u p x ->value_prefix YsJ YbAM p=true ->
Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R & C);split.
- intros L Input;exact(YFZ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypn x0 z ev ->(Links ev x0 /\Tables x0 /\Yk1 s x0 ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x0 z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x0 z ev msg Saved(YOI x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec y)).
refine(value_prefix_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E(Ly & Y & V);split.
+ exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After
(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Ly).
+ split;[|intros o View;exact(YGW o y z ev rec(f_equal(@Yx _)E)(V o View))].
change(spendable(Yl z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At(Iy & Y & V)Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(YahM s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\Yk1 s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(YjI _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(YazC _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(YbDT ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YbQc _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+ destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybh,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(Yrs y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
* exact(Yby2 s bs tx msg fence first ev rec a Fr Gap Hand
(fun w=>Links ev w /\Tables w /\Yk1 s w ev msg)Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
* split.
-- exact(N.le_trans _ _ _(YcbG y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y).
-- intros o View;destruct(V o View)as(Rj & Len);split.
++ exact(Ybcs _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++ refine(Yrs y z ev Len _).
destruct Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 My)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K' & Fw).
unfold Yj;apply(YF7(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
Qed.
End Loss.
End QbDq.

Module QcjU.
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
Import Qnr QfI QbrA QaHB QbKt QbMD Qxq QUt QbVY QY QT QU QgZ Qap QaJ QaF Qak QaE Qgx QaaC QaM QQ QJw Qid Qc2 QaH QJ Qag QajO QN Qay Qbh QgS QPh Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YbAl(value:v 64):N:=
if bool_decide(value=YIc)then 0 else 2300.
Definition value_args:list(exp 64):=[loc "value";loc "gw";Ya7(strlit "ev")64;Const(n2w 0);Const(n2w 0)].
Definition YbAO tail:=DecCall(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")
value_args(Seq YbVJ tail).

Definition Yd3X(value:v 64)request left:=FEMPTY |++ List.combine
(map strlit["value";"gas";"gas_left";"memory_cost";"extra_gas"])
[value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma YlHL value request left pc ls rt :
lookup_code Yi(strlit "calculate_message_call_gas")
[value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] = Some(pc,(ls,rt)) ->
(pc,ls,rt)=(Yh guestFn_calculate_message_call_gas,Yd3X value request left,Comb[One;One]).
Proof.
unfold lookup_code;assert(D:FLOOKUP Yi(strlit "calculate_message_call_gas")=
Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)],
(Yh guestFn_calculate_message_call_gas,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D;match goal with |- context[bool_decide ?P]=>destruct(bool_decide P)end;
intro E;[injection E as <- <- <-;reflexivity|discriminate E].
Qed.

Lemma YlHA {F} (s t:state 64 F)value request left out :
code s=Yi -> evaluate(Yh guestFn_calculate_message_call_gas,
set_locals(Yd3X value request left)s)=(Some(panSem.Return out),t) ->
exists debit child,out=panSem.RStruct[ValWord debit;ValWord child] /\
w2n child<=w2n debit+YbAl value /\ Yx t=Yx s.
Proof.
intros C E;set(st:=set_locals(Yd3X value request left)s)in *.
destruct(Yfy0 st t left request out C eq_refl eq_refl eq_refl eq_refl E)as
(stipend & Cases & Zero & debit & -> & Clamp).
exists debit,(debit+stipend)%w;split;[reflexivity|split].
- unfold word_add;rewrite w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono_l;unfold YbAl;destruct(bool_decide(value=YIc))eqn:Z.
+ apply bool_decide_spec in Z;subst value;rewrite(Zero eq_refl);reflexivity.
+ destruct Cases as[->| ->];[apply N.le_0_l|reflexivity].
- exact(YRz _(@YsA F 2)_ reserve_pure st t _ C E).
Qed.

Theorem YlHR {F}(s site:state 64 F)mark target tail ev request value:
mark(Seq YbVJ tail)=false ->mark(YbAO tail)=false ->FLOOKUP(locals s)(strlit "value")=Some value ->
mapped s ->YG ev ->YD s ev ->Ya s(strlit "gw")request ->
caller_path mark target site(YbAO tail)s ->
exists next debit child,caller_path mark target site tail next /\
FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child]) /\
reached(YbAO tail)s tail next /\YD next ev /\spendable next ev+w2n child<=spendable s ev+YbAl value.
Proof.
intros SeqOff Off Value M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold YbAO in Path.
destruct(Ya8q mark target site s(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")value_args(Seq YbVJ tail)Off Path)as(pc & ls & rt & v & mid & (vs & A & L & _) & Calc & More & Visit).
cbn[value_args OPT_MMAP]in A;change(eval s(loc "value"))with(FLOOKUP(locals s)(strlit "value"))in A;rewrite Value in A;
change(eval s(loc "gw"))with(FLOOKUP(locals s)(strlit "gw"))in A;rewrite Gw in A.
destruct(eval s(Ya7(strlit "ev")64))as[val|]eqn:G;[|discriminate A].
destruct(YPI _ _ _ G)as([left] & ->);injection A as <-.
fold(ValWord left)in L;rewrite C in L;apply YlHL in L;injection L as -> -> ->.
destruct(YlHA(dec_clock s)mid value request left v C Calc)as(debit & child & -> & Clamp & Frame).
unfold Yx in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc)as Cm;change(code mid=code s)in Cm.
set(cont:=set_var(strlit "mcg") (panSem.RStruct[ValWord debit;ValWord child]) (set_locals(locals s)mid))in *.
destruct(Y0Q _ _ _ _ _ _ More SeqOff)as(next & Charge & Rest).
destruct(YaQ YI YbVJ cont)as(j & W).
destruct(YBG cont next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & Args & Look & Pay & _ & -> & _).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child]))by
(unfold cont;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval loc]in Args;rewrite Mcg in Args;injection Args as <-.
change(code cont)with(code mid)in Look;rewrite Cm,C,Yagr in Look;injection Look as <- <- <-.
exists(set_locals(locals cont)paid),debit,child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YP _ _ _ _ Calc M).
assert(E:YD mid ev)by(unfold YD;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in * end.
split.
- destruct(Yc5c _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(YD mid e)in Ptr;unfold YD in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(YcK5 entry paid ev before debit rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(YD paid ev);unfold YD;rewrite Gp;exact E.
- change(spendable paid ev+w2n child<=spendable s ev+YbAl value).
pose proof(YaGa entry paid ev debit rv Mid Fr E eq_refl Pay)as Spend;change(spendable paid ev+w2n debit=spendable mid ev)in Spend.
assert(Same:spendable mid ev=spendable s ev)by(unfold spendable,Qbh.Ybh,Yj;
change(memory mid=memory s)in Mem;now rewrite Mem);lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhmH(s site:S)op ev request value target:
let body:=Yh(Yaz op)in
(op=241 \/op=242) ->FLOOKUP(locals s)(strlit "value")=Some value ->mapped s ->YG ev ->YD s ev ->Ya s(strlit "gw")request ->
caller_path YbU target site(YbAO(YME body))s ->
exists gas rest,eval site YGp=Some(ValWord gas) /\
caller_path YbU target site(YK7 body)rest /\
reached(YbAO(YME body))s(YK7 body)rest /\
YD rest ev /\spendable rest ev+w2n gas<=spendable s ev+YbAl value.
Proof.
intros body Kind V0 M Fr Act Req Path.
destruct(YlHR _ _ _ _ _ _ _ _ eq_refl eq_refl V0 M Fr Act Req Path)as(paid & debit & child & Walk & Mcg & Visit & E & Debit).
assert(Stable:preserves_to YbU(strlit "mcg")(YME body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen.
assert(Shape:YME body=Seq YbVv(YK7 body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Walk,Visit.
destruct(Y0Q _ _ _ _ _ _ Walk ltac:(unfold body;destruct Kind as[->| ->];reflexivity))as(rest & Store & Exit).
exists child,rest;split;[unfold YGp;cbn[eval];rewrite Seen;reflexivity|];split;[exact Exit|split].
{ rewrite Shape;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Store)). }
split.
- unfold YD;rewrite(proj2(Ybi _ _ _ _ Store));exact E.
- destruct(Yuk _ _ _ _ Store)as(v & V).
destruct(Yhd9 _ _ _ _ V)as(a & b & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ydy paid _ ev 184 E)V Store)as(_ & _ & Keep).
unfold spendable,Ybh,Yj in Debit|-*.
rewrite !Keep by(intro H;apply Ydg in H;change(dimword 64)with 18446744073709551616 in *;lia);exact Debit.
Qed.
End QcjU.

Module QdxD.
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
Import asm.
Import Qnr QfI QbKa QbKt QcjU QbMD QboA QmJ QUt QbVY QY Q44 QT QU QgZ Qap QaZA QaE QdQ QaaC QaM QQ QJw Qab QaH QJ Qag Qaa QN Qay Qbh QgS QPh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yhjw {F} target(s site:state 64 F)ev access transfer tail:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "access_cost")access ->
Ya s(strlit "transfer_cost")transfer ->w2n access+w2n transfer<dimword 64 ->
caller_path YsJ target site(Yb4a tail)s ->
exists next,caller_path YsJ target site tail next /\
reached(Yb4a tail)s tail next /\YD next ev /\spendable next ev+(w2n access+w2n transfer)<=spendable s ev.
Proof.
intros M Fr Act A T Fit Path.
pose proof(proj1 M)as C.
unfold Yb4a in Path.
destruct(Ya8q YsJ target site s(strlit "need")One(strlit "add_sat")
[Op Add[YG4 "access_cost";YG4 "transfer_cost"];RField 0(YG4 "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YG4 "need"])tail)
eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(YsA 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yx in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args.
destruct(eval s(RField 0(YG4 "x")))as[memory_cost|]eqn:Cost.
2:{ destruct(eval s(Op Add[YG4 "access_cost";YG4 "transfer_cost"]));discriminate Args. }
cbn[YG4 eval extra.OPT_MMAP]in Args;rewrite A,T in Args.
change(Some[ValWord(access+(transfer+n2w 0))%w;memory_cost]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(Ybkq entry mid(access+transfer)%w val ltac:(unfold Ya;change(FLOOKUP((FEMPTY |+ (strlit "a",ValWord(access+transfer)%w)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord(access+transfer)%w));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee & -> & Bound)end.
unfold word_add in Bound;rewrite w2n_n2w,N.mod_small in Bound by exact Fit.
set(entry:=set_var(strlit "need") (ValWord fee) (set_locals(locals s)mid))in *.

destruct(Y0Q _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(YaQ YI(panLang.Call(Some(None,None))(strlit "charge_gas")[YG4 "need"])entry)as(j & W).
destruct(YBG entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert(Need:Ya entry(strlit "need")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn[YG4 eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,Yagr in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YP _ _ _ _ Call M).
assert(E:YD mid ev)by(unfold YD;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(Yc5c _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(YD mid e)in Ptr;unfold YD in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(YcK5 debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(YD paid ev);unfold YD;rewrite Gp;exact E.
- change(spendable paid ev+(w2n access+w2n transfer)<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YaGa debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qbh.Ybh,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Lemma YlB2 {F} target(s site:state 64 F)ev access vz tail:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "access_cost")access ->
Ya s(strlit "vz")vz ->w2n access<=3000 ->
caller_path YsJ target site(YavB tail)s ->
exists next,caller_path YsJ target site tail next /\
reached(YavB tail)s tail next /\YD next ev /\
spendable next ev+(w2n access+Yhjq vz)<=spendable s ev.
Proof.
intros M Fr Act A V Small Path.
unfold YavB in Path.
destruct(YS3 _ _ _ _ _ _ _ _ Path eq_refl)as(init & [= <-] & SeqPath).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in *.
assert(First:reached(YavB tail)s(Seq Yd0N(Yb4a tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y0Q _ _ _ _ _ _ SeqPath eq_refl)as(after & Step & Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(Vz:Ya first(strlit "vz")vz)by
(unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
rewrite(evaluate_eqn(If _ _ _))in Step;cbn[evaluate_body YG4 eval]in Step;rewrite Vz in Step;cbn[ValWord word_cmp]in Step.
unfold Yhjq;destruct(bool_decide(vz=n2w 0)).
+ change(bool_decide(n2w 1=n2w 0:>word 64))with false in Step.
rewrite(evaluate_eqn(Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as <-.
destruct(Yhjw _ _ _ _ access(n2w 11300)_(path_mapped _ _ _ _ M Rafter)Fr Act
ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)
ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(change(w2n access+11300<18446744073709551616);lia)Next)as(u & Walk & R & Eu & Paid).
exists u;exact(conj Walk(conj(Yn _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
+ change(bool_decide(n2w 0=n2w 0:>word 64))with true in Step.
rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as <-.
destruct(Yhjw _ _ _ _ access(n2w 0)_(path_mapped _ _ _ _ M Rafter)Fr Act
ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)
ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(change(w2n access+0<18446744073709551616);lia)Next)as(u & Walk & R & Eu & Paid).
exists u;exact(conj Walk(conj(Yn _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
Qed.

 
Lemma YlBP {F} target(s site test tested:state 64 F)ev access vz a b c d tail:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "access_cost")access ->
Ya s(strlit "vz")vz ->100<=w2n access<=3000 ->
FLOOKUP(locals test)(strlit "a")=Some(YiK a b c d) ->
evaluate(Yh guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),tested) ->
caller_path YsJ target site(YavB tail)s ->
exists next,caller_path YsJ target site tail next /\
reached(YavB tail)s tail next /\YD next ev /\
spendable next ev+100+YbAl(YiK a b c d)+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros M Fr Act A V(Low & High)Value Test Path.
destruct(YlB2 _ _ _ _ _ _ _ M Fr Act A V High Path)as(u & More & R & E & Debit).
exists u;split;[exact More|split;[exact R|split;[exact E|]]].
unfold YbAl,YaER.
destruct(bool_decide(YiK a b c d=YIc))eqn:Z;[lia|].
assert(NZ:YiK a b c d<>YIc)by(intro H;apply(proj2(bool_decide_spec _))in H;congruence).
pose proof(Yb4w _ _ _ _ _ _ _ Value NZ Test)as Flag;injection Flag as ->.
change(spendable u ev+(w2n access+11300)<=spendable s ev)in Debit;lia.
Qed.
End QdxD.

Module QcjV.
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
Import QbKa QbKt QdxD QcjU QboA QmJ QY Q44 QT QU Qap QaZA QaE QaaC QaM QQ QJw Qab QJ Qag Qaa QN Qbh QgS QahO QPh.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YbAm {F}(s:state 64 F)a b c d :=
exists test tested vz,Ya s(strlit "vz")vz /\
FLOOKUP(locals test)(strlit "a")=Some(YiK a b c d) /\
evaluate(Yh guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),(tested:state 64 F)).

Definition Ydd4 tail:=DecCall(strlit "vz")One(strlit "u256_is_zero")[YG4 "value"]tail.

Lemma Yhmy {F} mark target(s site:state 64 F)a b c d tail:
mark(Ydd4 tail)=false ->code s=Yi ->FLOOKUP(locals s)(strlit "value")=Some(YiK a b c d) ->
caller_path mark target site(Ydd4 tail)s ->
exists next,caller_path mark target site tail next /\
reached(Ydd4 tail)s tail next /\Yx next=Yx s /\
(forall k,k<>strlit "vz" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
YbAm next a b c d.
Proof.
intros Off C V Path.
destruct(Ya8q mark target site s(strlit "vz")One(strlit "u256_is_zero")
[YG4 "value"]tail Off Path)as(pc & ls & rt & val & mid & (vs & Args & L & _) & Body & More & Visit).
cbn[extra.OPT_MMAP eval YG4]in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(test:=st)in * end.
pose proof(@Yf6 F(fun _=>false)
ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl test mid _ C Body)as D.
assert(A:FLOOKUP(locals test)(strlit "a")=Some(YiK a b c d))by reflexivity.
assert(W:exists vz,val=ValWord vz).
{ destruct(bool_decide(YiK a b c d=YIc))eqn:Z.
- apply bool_decide_spec in Z;rewrite Z in A;exists(n2w 1);exact(Yfk4 _ _ _ A Body).
- exists(n2w 0);refine(Yb4w _ _ _ _ _ _ _ A _ Body).
intro H;apply(proj2(bool_decide_spec _))in H;congruence. }
destruct W as(vz & ->).
eexists;refine(conj More(conj Visit(conj D(conj _ _)))).
- intros k Diff;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
- exists test,mid,vz;exact(conj eq_refl(conj A Body)).
Qed.

Lemma Yj4l {F} target(s site:state 64 F)ev cc a b c d tail:
mapped s ->YG ev ->YD s ev ->
FLOOKUP(locals s)(strlit "value")=Some(YiK a b c d) ->
(cc=false ->YbAm s a b c d) ->
caller_path YsJ target site(YYg cc tail)s ->
exists next,caller_path YsJ target site tail next /\
reached(YYg cc tail)s tail next /\YD next ev /\spendable next ev+100+YbAl(YiK a b c d)+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros M Fr Act Value Prior Path.
unfold YYg in Path.
destruct(YS3 _ _ _ _ _ _ _ _ Path eq_refl)as(init & [= <-] & SeqPath).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in *.
assert(First:reached(YYg cc tail)s(Seq YayR(if cc then Ydd4(YavB tail)else YavB tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y0Q _ _ _ _ _ _ SeqPath eq_refl)as(after & Step & Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(A:Yx after=Yx s /\(forall k,k<>strlit "access_cost" ->FLOOKUP(locals after)k=FLOOKUP(locals s)k) /\exists fee,Ya after(strlit "access_cost")fee /\100<=w2n fee<=3000).
{
rewrite(evaluate_eqn YayR)in Step;unfold YayR at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;
destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as <-.

split;[reflexivity|split].
{ intros k Diff;unfold first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;
destruct(decide _);congruence. }
exists(n2w 3000);split;[|split;vm_compute;discriminate || reflexivity].
unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as <-.
split;[reflexivity|split].
{ intros k Diff;unfold first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;
destruct(decide _);congruence. }
exists(n2w 100);split;[|split;vm_compute;discriminate || reflexivity].
unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}

destruct A as(Same & Keep & fee & Bind & Bounds).
assert(Ready:exists z,caller_path YsJ target site(YavB tail)z /\
reached(YYg cc tail)s(YavB tail)z /\Yx z=Yx s /\
Ya z(strlit "access_cost")fee /\YbAm z a b c d).
{ destruct cc.
- assert(Va:FLOOKUP(locals after)(strlit "value")=Some(YiK a b c d))by(rewrite Keep by discriminate;exact Value).
destruct(Yhmy YsJ _ _ _ _ _ _ _ _ eq_refl(proj1(path_mapped _ _ _ _ M Rafter))Va Next)as(z & N & R & D & K & T).
exists z;refine(conj N(conj(Yn _ _ _ _ _ _ Rafter R)(conj(eq_trans D Same)(conj _ T)))).
unfold Ya;rewrite K by discriminate;exact Bind.
- exists after;refine(conj Next(conj Rafter(conj Same(conj Bind _)))).
destruct(Prior eq_refl)as(test & tested & vz & Z & T).
exists test,tested,vz;split;[unfold Ya;rewrite Keep by discriminate;exact Z|exact T]. }
destruct Ready as(z & Walk & Rz & D & A & test & tested & vz & V & Val & Test).
assert(E:YD z ev)by(unfold YD;rewrite(f_equal snd D:globals z=globals s);exact Act).
destruct(YlBP _ _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Rz)Fr E A V Bounds Val Test Walk)
as(u & End & R & Eu & Paid).
exists u;split;[exact End|split;[exact(Yn _ _ _ _ _ _ Rz R)|split;[exact Eu|]]].
unfold spendable,Qbh.Ybh,Yj in Paid|-*;rewrite(f_equal fst D:memory z=memory s)in Paid;exact Paid.
Qed.
End QcjV.

Module QcuP.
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
Import QfI QbKa Qa8z QbrA QaHB QcjU QcjV Qxq QmJ QY QT QU Qap QaZA QaE Qgx QaM QQ Qbp Qab QbD QJ Qag QajO Qaa QN Qbh QgS QahO QPh QQM.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Definition Ycdv tail:=DecCall(strlit "gw")One(strlit "sat_word")[Var Local(strlit "gasv")](YbAO tail).

Lemma YhmG {F} target(site s:state 64 F)tail:
code s=Yi ->caller_path YbU target site(Ycdv tail)s ->
exists x request,caller_path YbU target site(YbAO tail)x /\
reached(Ycdv tail)s(YbAO tail)x /\
Ya x(strlit "gw")request /\FLOOKUP(locals x)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\Yx x=Yx s.
Proof.
intros C Path.
unfold Ycdv in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Ye4 _ Sv)as(request & ->).
pose proof Enter as(vs & Args & Look & Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(YsA 1 _ Check _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[reflexivity|exact Same]].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcuP.

Module Qc2c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbnC QbKa Qa8z QbrA QWp QSD QaHB QaAU QUK QcuP QbTw QbDq QcjU QcjV Qas Qxq QboA QmJ QY QT Qb8 Qap QaZA Qbu QaE Qgx QaD QaM QQ Qab QJ QajO Qaa QN Qbh QgS QahO QPh QQM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma Yf2F {F} target(x:state 64 F)body h:
caller_path YsJ target x body h ->
prefix_target(fun p=>YbU p ||YsJ p) []body=Some target ->
YbU target=false ->
caller_path YsJ(before_mark YbU target)x(before_mark YbU body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target YbU YsJ orb]in Test.
cbn[before_mark YbU];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YbU(Seq a b))eqn:C;[injection Test as <-;congruence|].
destruct(_ && _)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YbU(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Lemma YhmC {F} (s w:state 64 F)cc ev a b c d tail:
mapped s ->YG ev ->YD s ev ->
FLOOKUP(locals s)(strlit "value")=Some(YiK a b c d) ->
(cc=false ->YbAm s a b c d) ->
Y1M tail=true ->
caller_path Y1M tail w(YYg cc tail)s ->
spendable w ev+100+YbAl(YiK a b c d)+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros M Fr Act Val Prior Hit Path.
assert(P:caller_path YsJ(request_site Skip)w(YYg cc(request_site Skip))s).
{ unfold YYg,YavB,Yb4a in *.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
destruct cc;cbn beta iota in *.
all: match goal with H:caller_path _ _ _(Seq _ _)_ |- _ =>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
1: match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_ |- _ =>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all: match goal with H:caller_path _ _ _(Dec _ _ _ _)_ |- _ =>inversion H;subst end;[discriminate|eapply after_dec;[reflexivity|eassumption|eassumption|]].
all: match goal with H:caller_path _ _ _(Seq _ _)_ |- _ =>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
all: match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_ |- _ =>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all: match goal with H:caller_path _ _ _(Seq(Call _ _ _)_)_ |- _ =>inversion H;subst end.
all: try solve[destruct tail;first[discriminate Hit|discriminate]].
all: eapply after_seq;[reflexivity|eassumption|].
all: match goal with H:caller_path _ ?t _ ?t _ |- _ =>inversion H;subst;try congruence end.
all: apply at_mark;reflexivity.
}
destruct(Yj4l _ _ _ _ _ _ _ _ _ _ M Fr Act Val Prior P)as(u & Q & _ & _ & Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YlHV(entry site h:S)op ev rec a b c d target:
let body:=Yh(Yaz op)in
let region:=YYg(op=?242) (after_access body)in
(op=241 \/op=242) ->mapped entry ->YG ev ->YD entry ev ->
FLOOKUP(locals entry)(strlit "value")=Some(YiK a b c d) ->
((op=?242)=false ->YbAm entry a b c d) ->
caller_path YbU target site region entry ->
mapped h ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycdu s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)ev rec ->
let pre:=before_mark YbU body in
reached pre h(YYg(op=?242) (after_access pre))entry ->
(forall v,caller_path Y1M(after_access pre)v(YYg(op=?242)(after_access pre))entry ->
Live ev rec(ev+n2w 112)%w v) ->
exists gas rest,eval site YGp=Some(ValWord gas) /\
caller_path YbU target site(YK7 body)rest /\
reached region entry(YK7 body)rest /\YD rest ev /\
spendable rest ev+w2n gas+100+YaER(YiK a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path Mh Gap Stack Before AfterLog Writers pre At Init.
assert(Cut:prefix_target(fun p=>YbU p || YsJ p) []region=Some(Ycdv(YME body)))
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & After).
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
destruct(YhmB s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)
ev rec _ v x _ Mh Fr Gap Stack Before AfterLog Writers(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ R))Middle Check(Init v R))as(L & Less & _).
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 L))))))as Ex.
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
exists gas,rest;refine(conj Field(conj More(conj(Yn _ _ _ _ _ _ Visit(Yn _ _ _ _ _ _ Step Rr))(conj Er _)))).
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
lia.
Qed.
End Loss.
End Qc2c.

Module Qcbd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qbe Qh1 QbnC Qaa3 QbKa QDj QaeS QPb Qaf6 QWp QarQ QSD Qb31 QaHB QPW QaAU QUK QWK QaAo Qvg QbDq Qc2c QcjV Qas Qxq QmJ Qxl QY QT Qnv Qel Qb8 QcK QZ Qap QbV QaZA Qbu QaE Qgx QbQ QaD QhE Qp1 QpV QdN Qkl QaM QxX QQ QjR QeV Qer Qab QJ Qac Qag QbA Qj6 QajO QN QgS QahO Qam QQM Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition YcEZ f0:=before_mark Y1M(before_mark YbU(Yh f0)).
Lemma Ydd6 f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
Yj7(fun _=>false)(effect_function Yae0 5)(YcEZ f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).

Lemma YlHX(e y:state 64 F)f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
Live e ->evaluate(YcEZ f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

refine(Yzp _ e Live T _(Yoq _ _ Live T Yae0 _ M 5)M(fun _=>false)_ _(Ydd6 f0 Kind)e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yae0 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YcaN o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).

Qed.
End Prefix.

Lemma YgdF {F} (stop cut:prog 64->bool)target(site:state 64 F)body h first x:
caller_path cut first x body h ->
prefix_target(fun p=>stop p || cut p) []body=Some first ->stop first=false ->
caller_path stop target site first x ->caller_path stop target site body h.
Proof.
intros P;induction P;intros Test Off Tail;[exact Tail| | |].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Dec k sh e b))eqn:C.
+ injection Test as <-;congruence.
+ eapply after_dec;[exact C|eassumption|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Seq a b))eqn:C.
+ injection Test as <-;congruence.
+ destruct(_ && _)%bool in Test;[|discriminate Test].
eapply after_seq;[exact C|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(DecCall k sh f args q))eqn:C.
+ injection Test as <-;congruence.
+ eapply after_bind;[exact C|exact H0|exact H1|exact H2|exact H3|exact(IHP Test Off Tail)].
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yfhg start0 kb0 h f0 ev rec u:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->caller_path Y1M(after_access(before_mark YbU(Yh f0)))u(before_mark YbU(Yh f0))h ->
Live ev rec(ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive)Init Seed Walk.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(YbBy _ _ _ _ _ Walk)as(y & Run & E).
refine(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After
(f_equal(@Yx _)(eq_sym E))(f_equal(@memaddrs _ _)(eq_sym E))(f_equal(@be _ _)(eq_sym E))_).
refine(YlHX s bs tx msg fence first ev rec a Fr Gap Cls
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Theorem Yk4P start kb(entry site h:S)op ev rec a b c d target:
let body:=Yh(Yaz op)in
let region:=YYg(op=?242) (after_access body)in
(op=241 \/op=242) ->mapped entry ->YG ev ->YD entry ev ->
FLOOKUP(locals entry)(strlit "value")=Some(YiK a b c d) ->
((op=?242)=false ->YbAm entry a b c d) ->
caller_path YbU target site region entry ->
Yl h=Yl s ->Yab s ev ->Y7 s ->mapped s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycdu s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)ev rec ->
let pre:=before_mark YbU body in
caller_path Yaiw(YYg(op=?242) (after_access pre))entry pre h ->
exists gas rest,eval site YGp=Some(ValWord gas) /\
caller_path YbU target site(YK7 body)rest /\
reached region entry(YK7 body)rest /\YD rest ev /\
spendable rest ev+w2n gas+100+YaER(YiK a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers pre Access.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
refine(YlHV s bs pl rows n bo arr tx log buf address msg fence first lo entry site h op ev rec a b c d target
Kind M Fr Act Val Prior Path Mh Gap St Before After Writers(cut_path_reaches _ _ _ _ _ Access)_).
intros v Walk.
refine(Yfhg start kb h(Yaz op)ev rec v _ H Before After Buf Arena Ms Fr Gap St Layout Root Seed _).
- destruct Kind as[->| ->];[left|right];reflexivity.
- refine(YgdF _ _ _ _ _ _ _ _ Access _ eq_refl Walk).
unfold pre,body;destruct Kind as[->| ->];reflexivity.
Qed.
End Loss.
End Qcbd.

Module Qc2d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb3Z QbKa Qa8z QbrA Qb3Y QWp QciS QSD QaHB QbzZ QaAU QUK Qvg QbDq Qcbd QcjV Ql7 Qas Qxq QmJ QY QT QU Qb8 Qap QaZA Qbu QaE Qgx QbQ QaD Qhw QaaC Qkl QaM QQ Qbtc Qab QJ Qac Qag QajO Qaa QN Qbh QgS QahO QcN QQM Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition YlHB(p:prog 64):=match find_binding(strlit "value")p with
|Some(DecCall _ _ _ _ q)=>q|_=>Skip end.

Lemma value_bound(h u:state 64 HostMemory.HostMemory)op target:
let pre:=before_mark YbU(Yh(Yaz op))in
(op=241 \/op=242) ->caller_path Yaiw target u pre h ->
exists a b c d,FLOOKUP(locals u)(strlit "value")=Some(YiK a b c d).
Proof.
intros pre Kind Path.
set(tail:=YlHB pre).
assert(Cut:prefix_target(fun p=>Yaiw p ||YuD(strlit "value")p) []pre=
Some(DecCall(strlit "value")(Comb[One;One;One;One])(strlit "stack_pop")[]tail))
by(unfold tail,pre;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ Path Cut eq_refl)as(x & _ & Rest).
inversion Rest as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(YH2 v Sv)as(a & b & c & d & ->).
exists a,b,c,d;rewrite(path_local _ _ _ _ _(strlit "value")P ltac:(unfold tail,pre;destruct Kind as[->| ->];vm_compute;reflexivity)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YdIL(h u:state 64 HostMemory.HostMemory)ev mark target p:
mapped h ->YG ev ->YD h ev ->
caller_path mark target u p h ->prefix_gas mark Ydjj p=true ->
YD u ev /\spendable u ev<=spendable h ev.
Proof.
intros M Fr Act Path Check.
exact(YdMW(Yau7 ev) (Ydp9 ev) (Ydqb ev)_ _ _
(fun f=>YbKS(before_mark mark p)h ev f M Fr)_ _ _ _ _ Path Check(reached_root _ _)Act).
Qed.

Definition YlFv:=match find_binding(strlit "vz")(before_mark YbU(Yh guestFn_op_call))with
|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.

Lemma Yfzh(h u:state 64 HostMemory.HostMemory)ev target a b c d:
let pre:=before_mark YbU(Yh guestFn_op_call)in
mapped h ->YG ev ->YD h ev ->
FLOOKUP(locals u)(strlit "value")=Some(YiK a b c d) ->
caller_path Yaiw target u pre h ->
YD u ev /\spendable u ev<=spendable h ev /\YbAm u a b c d.
Proof.
intros pre M Fr Act Val Path.
assert(Cut:prefix_target(fun p=>Yaiw p ||YuD(strlit "vz")p) []pre=
Some(Ydd4(Seq YcKw YlFv)))by reflexivity.
destruct(YSF _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & Rest).
destruct(YdIL _ _ _ _ _ _ M Fr Act Early eq_refl)as(Ex & Less).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(vm_compute;reflexivity))in Val.
destruct(Yhmy Yaiw _ _ _ _ _ _ _ _ eq_refl(proj1 Mx)Val Rest)as(y & Y & Ry & Same & _ & test & tested & vz & Flag & Info).
destruct(Y0Q _ _ _ _ _ _ Y eq_refl)as(z & Guard & Z).
pose proof(path_mapped _ _ _ _ Mx Ry)as My.
pose proof(@Yf6 HostMemory.HostMemory(fun _=>false)ltac:(intros f Bad;discriminate Bad)
YcKw eq_refl y z _(proj1 My)Guard)as G.
assert(Eq:Yx z=Yx x)by exact(eq_trans G Same).
assert(Ez:YD z ev)by(unfold YD;rewrite(f_equal snd Eq:globals z=globals x);exact Ex).
pose proof(reached_child _ _ _ _ _ _ Ry(seq_right_run _ _ _ _ Guard))as Rz.
destruct(YdIL _ _ _ _ _ _(path_mapped _ _ _ _ Mx Rz)Fr Ez Z eq_refl)as(Eu & I).
split;[exact Eu|split].
- unfold spendable,Qbh.Ybh,Yj in I,Less|-*;rewrite(f_equal fst Eq:memory z=memory x)in I;lia.
- exists test,tested,vz;split;[|exact Info].
unfold Ya;rewrite(path_local _ _ _ _ _(strlit "vz")Y ltac:(vm_compute;reflexivity));exact Flag.
Qed.
Lemma Yf2A {F} target(x:state 64 F)body h:
caller_path Yaiw target x body h ->
prefix_target(fun p=>YbU p ||Yaiw p) []body=Some target ->
YbU target=false ->
caller_path Yaiw(before_mark YbU target)x(before_mark YbU body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target YbU orb]in Test.
rewrite H in Test;cbn[before_mark YbU];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YbU(Seq a b))eqn:C;[injection Test as <-;congruence|].
destruct(_ && _)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YbU(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YiZV start kb(site h:S)op ev rec target:
let body:=Yh(Yaz op)in
(op=241 \/op=242) ->YG ev ->caller_path YbU target site body h ->
Yl h=Yl s ->Yab s ev ->Y7 s ->mapped s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycdu s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)ev rec ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(YiK a b c d) /\
eval site YGp=Some(ValWord gas) /\
caller_path YbU target site(YK7 body)rest /\
reached body h(YK7 body)rest /\YD rest ev /\
spendable rest ev+w2n gas+100+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers.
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
destruct Ready as(Act & Less & Prior).
destruct(Yk4P s bs pl rows n bo arr tx log buf address msg fence first lo start kb entry site h op ev rec a b c d target
Kind(path_mapped _ _ _ _ Mh R)Fr Act Val Prior Rest H Buf Arena Ms Layout Root Seed Gap St Before After Writers Access)
as(gas & rest & Field & More & Visit & Er & Debit).
exists a,b,c,d,gas,rest;split.
- rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val.
- refine(conj Field(conj More(conj(Yn _ _ _ _ _ _ R Visit)(conj Er _)))).
change(spendable entry ev<=spendable(Yl h)ev)in Less;rewrite H in Less;exact(N.le_trans _ _ _ Debit Less).
Qed.
End Loss.
End Qc2d.

Module Qcbe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QyJ QaeS Qaf6 QWp QarQ Qbrt QSD QaeR Qalb QaaU QaHB QaAU QUK Qvg QbYw Qc2d QbDq Qas Qxq QmJ QT QXl QGP Qfq Qb8 Qan Qap QaZA Qbu QaE Qgx QbQ Qaj QaD QaV Qkl QaM QQ Qa6 Qab Qai Qao QJ Qac QajO Qaa QN QG QgS Qaz Qy8 Qam Qact Qaw Qa7.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yd32 input ctxt s0 k sys lower h op ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Ycx bs tx msg fence first s ev ->Ycdu s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YiUg input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Gap)as Lookup.
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yd3T s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "is_account_alive"))as[Account|Other].
{ exact(Accounts Cls Cell site f args x p ls rt val z(or_intror Account)Here Visit I0 Enter Body ltac:(congruence)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|intros q Q;apply High;pose proof(Ycz x ev rec(proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(YZ4 en z val(fun y=>Live ev rec a y /\(forall q,w2n rec<=w2n q ->memory y q=memory x q))Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(Ycz s ev rec Stack);lia].
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp).

Qed.
Theorem YgGE input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
let body:=Yh f0 in caller_path YbU target site body h ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(YiK a b c d) /\
eval site YGp=Some(ValWord gas) /\
caller_path YbU target site(YK7 body)rest /\
reached body h(YK7 body)rest /\YD rest ev /\
spendable rest ev+w2n gas+100+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap body Path.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(Yd32 input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
exact(YiZV s bs pl rows n bo arr tx log buf address msg fence first lo start kb site h op ev rec target
Op Fr Path H Buffer Arena Ms Layout Init Seed Gap Stack Before After Writers).
Qed.
End Loss.
End Qcbe.

Module QcIU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaeS QcHv QcHx Qaf6 QWp QarQ QSD QKJ Q8M QPW QR9 QaAU QaZ6 QUK QWK Qvg QbYw Qcbe Qci Qas Qxq Qkg QY QT Qkb Qb8 Qan QZ Qap QbV Qbg Qbu QaE Qgx QbQ Qaj QaD QaV QpV QdN Qkl QaM QQ QjR Qa6 QeV Qab QaMl Qai Qao QJ Qbv Qac Qag Qaa QN QG Qaz Qaw Qa7.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yfhc input ctxt s0 k sys lower h op ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
let pre:=before_mark YbU(Yh f0)in
forall mark target x,(mark=sender_site \/mark=Yqw) ->
caller_path mark target x pre h ->
Live ev rec(ev+n2w 112)%w x /\
(mark=Yqw ->Yj x ev 32=Yj s ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap pre mark target x0 CutMark Path0.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(Yd32 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Price.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yd3T s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(Step:forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark YbU(Yh f0))h site x ->
Live ev rec a x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->
Live ev rec a z /\record_words x z rec /\(f<>strlit "extend_memory" ->Yj z ev 32=Yj x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

enough(Live ev rec a z /\record_words x z rec /\Yj z ev 32=Yj x ev 32)as(J0 & J1 & J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Foot:Live ev rec a z /\forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ destruct(classic(f=strlit "get_account"))as[Account|Other].
- exact(Accounts Cls Cell site f args x p ls rt val z(or_introl Account)Here Visit I0 Enter Body Sender).
- exact(Price site f args x p ls rt val z ltac:(tauto)Here Visit I0 Enter Body). }
destruct Foot as(Lz & W);split;[exact Lz|split].
- intros i I;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt ev);pose proof(Ybxe ev rec Gap i I);destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- unfold Yj;apply W;destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Writers:forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcC(before_mark YbU(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0 & Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz & W & _).
exact(conj Lz(YpK s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }

pose proof(cut_path_reaches _ _ _ _ _ Path0)as At.
destruct(YfW _ _ _ _ _ Path0)as(y & Exec & Eq).
destruct(YePp s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h y f0 None mark
Kind Mh CutMark Writers InitH Exec Logic.I)as(Iy & _).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
split.
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x0
Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YP _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy).
- intros ->.
assert(Init32:Yj h ev 32=Yj s ev 32)by(unfold Yj;now rewrite(f_equal memory H:memory h=memory s)).
unshelve epose proof(YePu s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h y f0 None Kind Mh _
(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz & Len).
+ intros site f args Name Here x p ls rt v z Visit(I0 & Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ymf in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne & Ng & F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v z Visit I0 Enter Body Good)as(Ly & _ & L).
exact(conj Ly(eq_trans(L Ne)Lx)).
+ unfold Yj;rewrite <-(f_equal fst Eq:memory y=memory x0);exact Len.
Qed.
End Loss.
End QcIU.

Module QbDr.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import QT Qax QbV Qgx Qbi Qbz QaM QaMl QJ QajO QN Qact.
Open Scope N_scope.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_sequence_spine b
|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f &&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(Ye5 _ _ _ _ C Edge)as Cu;
cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.

Definition expansion_bad:=Eval vm_compute in grow_bad Yqw[]20.
Definition YbYJ f:=negb(Ydv expansion_bad f).
Example expansion_closed:forallb(YaE Yqw YbYJ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ybex {F} op(h rest:state 64 F):
let body:=Yh(Yaz op)in
(op=241 \/op=242) ->code h=Yi ->reached body h(YK7 body)rest ->
caller_path Yqw(YK7 body)rest body h.
Proof.
intros body Kind C R.
refine(sequence_spine_path Yqw YbYJ expansion_closed body _ h rest _ C R _);
unfold body;destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End QbDr.

Module QcjW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaf6 QWp QSD QaHB Qc18 QaAU QUK Qvg QcIU QbDr Qcbe Qas Qxq QmJ QT Qb8 Qan Qga Qap QaZA Qbu QaE Qgx QbQ QrS Qaj QaD QaaC Qa0 Qkl QaM QQ Qa6 Qab QaMl Qai QJ Qac QajO Qaa QN QG QgS Qaz Qaw.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YevR {F} target(x:state 64 F)body h:
caller_path Yqw target x body h ->
prefix_target(fun p=>YbU p ||Yqw p) []body=Some target ->
YbU target=false ->
caller_path Yqw(before_mark YbU target)x(before_mark YbU body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target YbU orb]in Test.
rewrite H in Test;cbn[before_mark YbU];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YbU(Seq a b))eqn:C;[injection Test as <-;congruence|].
destruct(_ && _)%bool in Test;[|discriminate].
eapply after_seq;[exact H|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YbU(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Definition YbSd body:=match YK7 body with Seq _ rest=>rest|_=>Skip end.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YiGr input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
Ydp s ev ->let body:=Yh f0 in caller_path YbU target site body h ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(YiK a b c d) /\
eval site YGp=Some(ValWord gas) /\
caller_path YbU target site(YbSd body)rest /\
reached body h(YbSd body)rest /\YD rest ev /\
spendable rest ev+w2n gas+100+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(YgGE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(Ybex op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>YbU p ||Yqw p) []body=Some(YK7 body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YevR _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
destruct(Yfhc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
Yqw _ rest(or_intror eq_refl)E)as((((Wa & St & _) & _) & Bf & Ga) & L).
assert(Aligned:Ydp rest ev)by exact(Yrs s rest ev Len(L eq_refl)).
assert(Shape:YK7 body=Seq(discard "extend_memory"[YZ8])(YbSd body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YK7 body)rest)in R.
change(caller_path YbU target site(YK7 body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y0Q _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(YiGt start rest z ev rec _ M0(Yn _ _ _ _ _ _ Hit Rc)
Fr Gap(conj St Aligned)Bf Ga Call)as(_ & Ez & Debit).
exists a,b,c,d,gas,z;refine(conj Val(conj Field(conj Next(conj(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))(conj Ez _))))).
lia.
Qed.
End Loss.
End QcjW.

Module QdxE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbnC Qazp Qa8z Qaf6 QWp QSD QaAU QUK Qvg QcuP QcjW QbDr QbTw QbDq Qcbd Qcbe Qci Qas Qxq QT Qb8 Qan Qga Qap Qbu Qgx QbQ Qaj QaD Qkl QaM QQ Qa6 Qab QaMl Qai QJ Qac Qag QajO Qaa QN QG Qaz QahO QPh QQM Qaw.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YlH1 input ctxt s0 k sys lower h op ev rec kb rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
Ydp s ev ->let body:=Yh f0 in reached body h(YK7 body)rest ->
Ylv s ev rec rest.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body R.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(Yd32 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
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
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yfhg s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Price)as LiveV.
assert(Check:value_prefix YsJ YbAM(after_access pre)=true)
by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(YhmB s bs pl rows n bo arr tx log buf address msg fence first lo h f0
ev rec _ v x _ Mh Fr Gap Stack Before After Writers(cut_path_reaches _ _ _ _ _ Price)Middle Check LiveV)as(_ & _ & Transfer).
pose proof(path_mapped _ _ _ _ Mh(cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(YfW _ _ _ _ _ EndPath)as(y & Eval & Same).
apply(YGW s y rest ev rec(eq_sym Same)).
refine(YapP _ x y s ev rec None _ Mx Fr Gap(Transfer s _)Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- destruct(YfW _ _ _ _ _ Price)as(z & Exec & Eq).
apply(YGW s z v ev rec(eq_sym Eq)).
refine(YapP _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
+ unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
+ refine(YGW s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End QdxE.

Module QdxF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp QDj Qbw3 QaeS Qaf6 QWp QSD QR9 QdxC QaAU QUK Qvg QbTe QcIU QcjW QbYw QdxE Qcbe Qas Qxq Qkg QT Qb8 Qan Qga QZ Qap QaE Qgx QbQ QrS Qaj QaD QaaC Qa0 Qkl QaM QQ Qa6 Qab Qai QJ Qac QajO Qaa QN QG Qaz Qaw Qa7.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YiUA input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
Ydp s ev ->let body:=Yh f0 in caller_path YbU target site body h ->
Ylv s ev rec site.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(YgGE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(YlH1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb rest
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len R)as View.
assert(Shape:YK7 body=Seq(discard "extend_memory"[YZ8])(YbSd body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YK7 body)rest)in R.
change(caller_path YbU target site(YK7 body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y0Q _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(Ybrl start rest z s ev rec _ M0(Yn _ _ _ _ _ _ Hit Rc)
Fr Gap View Call)as(_ & Vz & _).
assert(Sh:YbSd body=Y2F op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
refine(YlIN op h z site s ev rec target Op Mh Fr Gap _ At Vz Next).
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
intros node x args p ls rt val fin Visit Mark Here Enter Run(((St & Obs) & _) & L).
destruct(Yfhc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
sender_site _ x(or_introl eq_refl)Visit)as(Lx & _).
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(ptr:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(Yd3T s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val fin
(or_introl eq_refl)Here(cut_path_reaches _ _ _ _ _ Visit)Lx Enter Run(fun _=>Mark))as((((_ & Sf & _) & _) & Bf & Ga) & Keep).
refine(conj(conj(conj Sf _)(conj Bf Ga))(Yrs x fin ev L _)).
- intros q I;rewrite <- (Obs q I);apply Keep.
destruct I as([(off & Low & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite Yq by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Loss.
End QdxF.

Module QdxG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QciV QaXW QcaD QbSR QaHB Qba3 QY QT Qn9 QU Qqs Qb8 Qap QaF Qak QaE QBF QLv QFp QatO QQ QaC Qfb QaY Qj6 QN Qav Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).

Lemma Yh3F(x z:S):
mapped x ->Yaw x ev rec ->evaluate(clear_empty,x)=(None,z) ->Yj z ev 32=Yj x ev 32.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qav.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbI _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
apply Keep;intros i In E;apply Ydg in E;cbn[List.In]in In;
change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma YgTR(s t:S):
YD s ev ->evaluate(cr_s2,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Ev E.
change(evaluate(Yt5 72 "reservoir",s)=(None,t))in E.
destruct(YaYZ _ _ _ _ E)as(e & _ & _ & Act & _ & _ & _ & Other).
unfold YD in Ev;rewrite Ev in Act;injection Act as <-.
apply Other;intro H;apply Ydg in H;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma YiUu(s t:S)p:
(p=Yyd \/p=YAF) ->mapped s ->Yaw s ev rec ->
evaluate(p,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=Yas5(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold Yas5 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(YaxV ev rec Fr Gap Yamw s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YP _ _ _ _ Push M)as M1.
destruct(YdH _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(Ya3 _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(Yeh8 ev rec Fr Gap d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YP _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(Ya76 ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
pose proof(YaJj _ _ _ _ _ _ _ Ck M Fr Gap Q Push Logic.I)as K1.
pose proof(Yh3F d m2 M1(proj1(proj1 Q1))Rc)as K2.
change(Yj m2 ev 32=Yj m1 ev 32)in K2.
assert(K3:Yj m3 ev 32=Yj m2 ev 32).
{ destruct(Yuk _ _ _ _ St1)as(w & Vw).
change(evaluate(panLang.Store(Yfl(strlit "ev")64)
(Op asm.Add[Ya7(strlit "ev")64;YGp]),m2)=(None,m3))in St1.
change(eval m2(Op asm.Add[Ya7(strlit "ev")64;YGp])=Some w)in Vw.
destruct(YDM _ _ _ _ Vw)as(reg & g & A & B & ->).
pose proof(Ydy m2 _ ev 64(proj1(proj1(proj1(proj1 Q2)))))as Addr.
apply(proj2(proj2(YbE _ _ _ _ _ _ Addr Vw St1))).
intro H;apply Ydg in H;change(dimword 64)with 18446744073709551616 in *;lia. }
change(Yj u ev 32=Yj s ev 32).
rewrite <-K1,<-K2,<-K3.
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- exact(YgTR m3 u E3 Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite <-(YgTR m3 m4 E3 St2).
rewrite S2 in St2.
pose proof(Ya76 ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(YdIN m4 u ev(YP _ _ _ _ St2(YP _ _ _ _ St1 M2))
Fr(proj1(proj1(proj1(proj1 Q4))))IfR).
Qed.

Lemma YiUy(s t:S)p ex:
(p=Yyd \/p=YAF) ->mapped s ->Yaw s ev rec ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yamw q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold Yas5;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(Yzt _(YmM 16)_ Safe m t ex(proj1(YP _ _ _ _ Push M))Rest).
- exact(YaJj _ _ _ _ _ _ _(proj1 cr_checks)M Fr Gap Q Push eq_refl).
Qed.
End PaidReject.
End QdxG.

Module QdxH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qnr Qd6 QapL QciV QaXW QcaD QaHB QY QT Qn9 QU Qqs Qb8 Qap QaF Qak QaE QL9 Qa0 QBF QLv QFp QatO QQ QaH QaC Qfb QaY QahI Qcf QJ Qj6 Qvf QN Qay Qbh QgS Qav Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).

Lemma YiUm(s t:S):
mapped s ->Ya0 s ev rec ->evaluate(Yamw,s)=(None,t) ->
locals t=locals s /\ spendable t ev=spendable s ev.
Proof.
intros M(Ev & Cur & Empty & Stack)Push.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(discard "stack_push" args,s)=(None,t))in Push.
destruct(YaQ YI(discard "stack_push" args)s)as(k & W).
destruct(YBG s _ _ _ k Push W)as(vs & p & ls & sh & value & z & j & Args & Lookup & Body & _ & -> & _).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
split;[reflexivity|].
exact(YeUB(set_locals ls(dec_clock s))z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.

Lemma Yh3G(x z:S):
mapped x ->Yaw x ev rec ->evaluate(clear_empty,x)=(None,z) ->locals z=locals x /\spendable z ev=spendable x ev.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qav.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbI _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
split;[reflexivity|].
change(spendable u ev=spendable x ev).
unfold spendable,Ybh,Yj.
rewrite !Keep;[reflexivity| |];intros i In E;apply Ydg in E;
change(dimword 64)with 18446744073709551616 in *;cbn[List.In]in In;lia.
Qed.

Lemma YiUv(s t:S)gas:
YD s ev ->eval s YGp=Some(ValWord gas) ->
evaluate(cr_s1,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Ev Gas E.
change(evaluate(panLang.Store(Yfl(strlit "ev")64)
(Op asm.Add[Ya7(strlit "ev")64;YGp]),s)=(None,t))in E.
destruct(Yuk _ _ _ _ E)as(v & V).
destruct(YDM _ _ _ _ V)as(reg & g & A & B & ->).
rewrite Gas in B;injection B as <-.
pose proof(Ydy s _ ev 64 Ev)as Addr.
pose proof(Ym5 _ _ _ _ Addr A)as Reg.
destruct(proj2(YbE _ _ _ _ _ _ Addr V E))as(Total & Keep).
unfold spendable,Ybh,Yj in *.
rewrite(Keep(ev+n2w 192)%w)by(intro H;apply Ydg in H;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite Total,Reg;pose proof(YaE0 reg gas);lia.
Qed.

Lemma Yf2G(s t:S):
YD s ev ->evaluate(cr_s2,s)=(None,t) ->spendable t ev=spendable s ev.
Proof.
intros Ev E.
change(evaluate(Yt5 72 "reservoir",s)=(None,t))in E.
destruct(YaYZ _ _ _ _ E)as(e & _ & _ & Act & _ & _ & _ & Other).
unfold YD in Ev;rewrite Ev in Act;injection Act as <-.
unfold spendable,Ybh,Yj.
rewrite Other,Other by(intro H;apply Ydg in H;change(dimword 64)with 18446744073709551616 in *;lia).
reflexivity.
Qed.

Lemma YiUt(s t:S)p gas:
eval s YGp=Some(ValWord gas) ->
(p=Yyd \/p=YAF) ->mapped s ->Yaw s ev rec ->
evaluate(p,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Gas Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=Yas5(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold Yas5 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(YaxV ev rec Fr Gap Yamw s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YP _ _ _ _ Push M)as M1.
destruct(YdH _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(Ya3 _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(Yeh8 ev rec Fr Gap d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YP _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(Ya76 ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
destruct(YiUm s m1 M(proj1 Q)Push)as(L1 & C1).
destruct(Yh3G d m2 M1(proj1(proj1 Q1))Rc)as(L2 & C2).
assert(G2:eval m2 YGp=Some(ValWord gas)).
{ unfold YGp in *;cbn[eval]in Gas|-*;rewrite L2;unfold d;
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L1;exact Gas. }
pose proof(YiUv m2 m3 gas(proj1(proj1(proj1(proj1 Q2))))G2 St1)as C3.
change(spendable m2 ev=spendable m1 ev)in C2.
change(spendable u ev<=spendable s ev+w2n gas).
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- rewrite(Yf2G m3 u E3 Rest2);lia.
- destruct(Ya3 _ _ _ _ Rest2)as(m4 & St2 & IfR).
pose proof(Yf2G m3 m4 E3 St2)as C4.
rewrite S2 in St2.
pose proof(Ya76 ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
pose proof(YcL1 m4 u ev(YP _ _ _ _ St2(YP _ _ _ _ St1 M2))
Fr(proj1(proj1(proj1(proj1 Q4))))IfR)as C5;lia.
Qed.

Lemma YiUx(s t:S)p ex:
(p=Yyd \/p=YAF) ->mapped s ->Yaw s ev rec ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->spendable t ev=spendable s ev.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yamw q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold Yas5;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(Yzt _(YmM 16)_ Safe m t ex(proj1(YP _ _ _ _ Push M))Rest).
- destruct(proj1 Q)as(Ev & Cur & Empty & Stack).
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
destruct(YeoV s t args ev ex M Fr Ev(Yc1L _ _ Stack)Push)as(_ & _ & Data).
unfold spendable,Ybh,Yj;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
Qed.
End PaidReject.
End QdxH.

Module QdxI.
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
Import asm.
Import Qazp QavU QasW QcaD QbSR QaHB Qba3 QdxG QdxH QeL Qjf Qga Qap QCD QLv QFp QQ QEi Qer Qac QN QgS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiUr(a site post fin y:S)ev rec p gas value:
(p=Yyd \/p=YAF) ->mapped site ->YG ev ->w2n rec+104<=w2n ev ->
Ylv a ev rec site ->eval site YGp=Some(ValWord gas) ->
spendable site ev+w2n gas<=spendable a ev ->
evaluate(p,site)=(None,post) ->
evaluate(QCD.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->YlF a y ev rec.
Proof.
intros Kind M Fr Gap(((St & Obs) & _) & Len)Gas Budget Run Tail Fy.
pose proof(YP _ _ _ _ Run M)as Mp.
destruct(proj1(YePE ev rec Fr Gap site post p Kind M St Run))as(Live & Watch).
assert(B:Ydo a post ev rec).
{ split;[exact Live|intros addr In;rewrite(Watch addr In);exact(Obs addr In)]. }
destruct(Yfad post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E & R & _) & _) & W).
change(YlF a(Yl y)ev rec);rewrite Fy.
split;[exact W|split].
- refine(Yrs post fin ev _(YaJj _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap(proj1 B)Tail Logic.I)).
exact(Yrs site post ev Len(YiUu ev rec Fr Gap site post p Kind M St Run)).
- left;refine(conj E(conj R _)).
assert(Static:Yd9(effect_function Yyp 1)QCD.after_started=true)by reflexivity.
pose proof(proj2(YbuX _ _ _ ev rec _ _ Static Mp Fr(proj1(proj1 B))Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
exact(N.le_trans _ _ _(YiUt ev rec Fr Gap site post p gas Gas Kind M St Run)Budget).
Qed.

Theorem YiUs(a site y:S)ev rec p ex:
(p=Yyd \/p=YAF) ->mapped site ->YG ev ->w2n rec+104<=w2n ev ->
Ylv a ev rec site ->spendable site ev<=spendable a ev ->
evaluate(p,site)=(Some(Exception(strlit "EvmErr")ex),y) ->YqH a y ev rec.
Proof.
intros Kind M Fr Gap(((St & Obs) & _) & Len)Budget Run.
destruct(proj1(YePF ev rec Fr Gap site y p ex Kind M St Run))as(((E & R & Emp & _) & _) & Watch).
refine(conj E(conj R(conj Emp(conj _(conj _ _))))).
- intros addr In;rewrite(Watch addr In);exact(Obs addr In).
- exact(Yrs site y ev Len(YiUy ev rec Fr Gap site y p ex Kind M St Run)).
- rewrite(YiUx ev rec Fr site y p ex Kind M St Run);exact Budget.
Qed.
End QdxI.

Module QaM1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qazp QavU QasW QaHB QdxI Qxq QT Qap QCD QBF QLv QFp QQu QaM QQ QeV Qbp QJ QN QgS QcE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YT3(a y:S)ev rec(r:option(result 64)):Prop:=
match r with
| Some(panSem.Return _) =>YlF a y ev rec
| Some(Exception _ _) =>YqH a y ev rec
| _ =>False end.

Theorem YlHD(a h u last:S)f target r ev rec gas:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
prefix_target YbU[] (Yh f)=Some target ->
mapped u ->YG ev ->w2n rec+104<=w2n ev ->Ylv a ev rec u ->
eval u YGp=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->
reached(Yh f)h target u ->evaluate(target,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YT3 a last ev rec r \/
exists pay,(pay=cc_pay \/pay=Yum) /\ reached(Yh f)h pay u /\
((exists v m,r=Some(panSem.Return v) /\evaluate(pay,u)=(None,m) /\evaluate(after_started,m)=(r,last)) \/
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(pay,u)=(r,last))).
Proof.
intros Kind Cut Mu Fr Gap View Gas Budget Site Run Flow.
assert(Parts:exists reject pay,(reject=Yyd \/reject=YAF) /\
(pay=cc_pay \/pay=Yum) /\target=Seq(If YyF reject pay)after_started /\
falls_through(If YyF reject pay)=true).
{ destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
exists YAF,Yum;rewrite call_tail_shape in Sh;auto.
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
exists Yyd,cc_pay;rewrite cc_tail_shape in Sh;auto. }
destruct Parts as(reject & pay & Reject & Pay & -> & FT).
set(test:=If YyF reject pay)in *.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
destruct(seq_split _ _ _ _ _ Run)as[(m & Test & Tail)|(_ & Test)].
- destruct Flow as[(v & ->)|(ex & ->)].
2:{ exfalso;refine(Yjh(after_started,_)_(eq_refl:evm_free Yeu after_started=true)_ _ Tail ex eq_refl).
exact(proj1(YP _ _ _ _ Test Mu)). }
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ left;exact(YiUr a u m last last ev rec reject gas v Reject Mu Fr Gap View Gas Budget Test Tail eq_refl).
+ right;exists pay;split;[exact Pay|split;[exact Reach|left;exists v,m;auto]].
- pose proof(Yih test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ left;exact(YiUs a u last ev rec reject ex Reject Mu Fr Gap View ltac:(lia)Test).
+ right;exists pay;split;[exact Pay|split;[exact Reach|right;exists ex;auto]].
Qed.
End QaM1.

Module QdxJ.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qbe QyJ QbKb QR9 QbTe Qci Qadi Qxq QY QT Qap QaF Qak QaE Qgx QaM Qao QJ Qa8 Qaa QN Qbh QgS Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Lemma YkKi {F} target(u next:state 64 F)q ev(rec:word 64):
YG ev ->w2n rec+104<=w2n ev ->YD next ev ->
caller_path YbU target u
(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next ->
exists x,reached(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next q x /\
caller_path YbU target u q x /\spendable x ev=spendable next ev.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YaDH,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
destruct(YbE _ _ _ _ _ _(Ydy st _ ev 72 Ev)
(eq_refl:eval st(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))E)as(_ & _ & Keep);
unfold spendable,Ybh,Yj;rewrite !Keep by(intro Bad;apply Ydg in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity
end.
Qed.

Definition Yg4o {F} op(h:state 64 F)ev:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(Yey op)h ->sender_site site=true ->
YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
spendable z ev=spendable x ev.

Lemma Ylgy {F} op(h next u:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->code h=Yi ->YG ev ->w2n rec+104<=w2n ev ->
Yg4o op h ev ->
reached(Yh(Yaz op))h(Y2F op)next ->
YD next ev ->caller_path YbU target u(Y2F op)next ->
spendable u ev=spendable next ev.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(YdWb op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(YkKi _ _ _ _ _ _ Fr Gap Ev Path)as(x & Site & Tail & Len).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YdV9 _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YdWa _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfW _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlG _ _ _ _ At)C)).
pose proof(Ydf _(YbP 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite <-Len,<-Same;unfold spendable,Ybh,Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QdxJ.

Module QdxK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaeS Qaf6 QWp QSD QaHB QR9 QaAU QUK Qvg QbTe QcIU QcjW QbYw QdxJ Qas Qxq QmJ Qkg QY QT Qb8 Qan Qga QZ Qap QaZA QaE Qgx QbQ Qaj QaD Qkl QaM QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qbh QgS Qaz Qaw Qa7.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YiUz input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
Ydp s ev ->let body:=Yh f0 in caller_path YbU target site body h ->
exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(YiK a b c d) /\
eval site YGp=Some(ValWord gas) /\
spendable site ev+w2n gas+100+YaER(YiK a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(YiGr s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Shape:YbSd(Yh(Yaz op))=Y2F op)
by(destruct Op as[->| ->];reflexivity).
unfold f0 in Walk,R;rewrite Shape in Walk,R.
enough(Yg4o op h ev)as W by
(rewrite(Ylgy op h rest site ev rec target Op(proj1 Mh)Fr Gap W R Er Walk);exact Budget).
intros node x args p ls rt val z Visit Mark Here Enter Call.
destruct(Yfhc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
sender_site _ x(or_introl eq_refl)Visit)as(Lx & _).
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(ptr:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(Yd3T s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val z
(or_introl eq_refl)Here(cut_path_reaches _ _ _ _ _ Visit)Lx Enter Call(fun _=>Mark))as(_ & Keep).
unfold spendable,Qbh.Ybh,Yj.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End Loss.
End QdxK.

Module Qb34.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import ListNotations.
Import QY Qbe Q8v QaHB Qci QG2 QjN QT QU Q3M Qbu QLv QFp QQu QaM QeV QJ Qac Qag Qj6 Qa8 QN Qln QRJ Qavy.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst Yh.

Lemma YgzO {F} gas pay root(start u m:state 64 F):
eval u YGp=Some(ValWord gas) ->(pay=cc_pay \/ pay=Yum) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en /\Yx en=Yx u /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\YDt u en /\Ya en(strlit "gas")gas.
Proof.
intros Gas Pay C R Run.
assert(Sh:Yb53 pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in R,Run;destruct(YaKE _ _ _ _ _ _ _ _ C R Run)as(e1 & l1 & R1 & M1 & C1 & Run1 & -> & Slots1).
rewrite E2 in R1,Run1;destruct(YaKE _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2 & l2 & R2 & M2 & C2 & Run2 & -> & Slots2).
rewrite E3 in R2,Run2;destruct(YaKE _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3 & l3 & R3 & M3 & C3 & Run3 & -> & Slots3).
rewrite E4 in R3,Run3;destruct(YaKE _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4 & l4 & R4 & M4 & C4 & Run4 & -> & Slots4).
rewrite E5 in R4,Run4.
destruct(YaLZ _ _ _ e4 l4 Run4)as(b & ls & rt & flag & mid & Entry & Body & ->).
pose proof Entry as(vs & _ & Look & _);rewrite C4 in Look;apply YajO in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
1:{ pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some YRW \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YcRP _ _ _ _ _ _ A3 A4 Eval L)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite <-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A0:List.nth_error args 0=Some YGp)
by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YcnW _ _ _ _ _ _ A0 Eval L)as(g & Amount & LocalGas).
unfold YGp in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slots4,Slots3,Slots2,Slots1 in Amount by discriminate.
rewrite Gas in Amount;injection Amount as <-;exact LocalGas. }
rewrite !YbJg by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.

Lemma Yj3k {F} gas pay root(start u m:state 64 F)err:
eval u YGp=Some(ValWord gas) ->(pay=cc_pay \/pay=Yum) ->
code u=Yi ->reached root start pay u ->evaluate(pay,u)=(Some(Exception evm_tag err),m) ->
exists en mid,reached root start(Yh guestFn_generic_call)en /\Yx en=Yx u /\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl m=Yl mid /\
Ya en(strlit "gas")gas.
Proof.
intros Gas Kind C R Run.
assert(Cut:prefix_target gen_mark[]pay=Some(dc_q(dc_q(dc_q(dc_q pay)))) /\
evm_error_free(evm_safe_callee 16)(before_mark gen_mark pay)=true /\
arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark pay)=true)
by(destruct Kind as[->| ->];[exact cc_pay_cut|exact call_pay_cut]).
destruct Cut as(CutG & Safe & RO).
assert(Sh:Yb53 pay)by(destruct Kind as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(_ & _ & _ & _ & E5).
destruct(YCt _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v & last & Path & Site & Bind)].
{ exfalso;exact(Yzt _(YmM 16)(before_mark gen_mark pay)Safe u m err C Early). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Ydf _(YbP 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(Yd6P _ _ _ v last _ _ Bind)as(b & ls & rt & zz & Entry & Body & SF).
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Site),<-(YlG _ _ _ _ R);exact C).
pose proof Entry as(vs & Eval & Look & _);rewrite Cv in Look.
assert(A0:List.nth_error(call_args(dc_q(dc_q(dc_q(dc_q pay)))))0=Some YGp)
by(destruct Kind as[->| ->];reflexivity).
destruct(YcnW _ _ _ _ _ _ A0 Eval Look)as(g & Amount & LocalGas).
assert(Keys:prefix_target gen_mark[strlit "mcg"]pay=Some(dc_q(dc_q(dc_q(dc_q pay)))))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YchW _ _ _ _ _ _ Path Keys(strlit "mcg") (or_introl eq_refl))as Slot.
unfold YGp in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slot,Gas in Amount;injection Amount as <-.
apply YajO in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx v=Yx u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact(conj SF LocalGas)]].
Qed.
End Qb34.

Module Qbip.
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
Import Qazp QavU QaHB Qba3 Qc19 Qb34 QaM1 Qxq QY QT QU Qga Qap QCD QpV QaM QQ Qbp Qab QJ Qac Qag QN Qbh QgS Qj3.
Import Q8v.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma Yf2J(a u en:S)ev rec(gas:word 64):
Yx en=Yx u ->Ylv a ev rec u ->
spendable u ev+w2n gas<=spendable a ev ->
Ylv a ev rec en /\spendable en ev+w2n gas<=spendable a ev.
Proof.
intros D(B & L)Budget.
pose proof(f_equal fst D:memory en=memory u)as Mem.
split;[split;[exact(rjbL_data a u en ev rec D B)|apply(Yrs u en ev L);now rewrite Mem]|].
unfold spendable,Ybh,Yj;rewrite Mem;exact Budget.
Qed.

Theorem Yd31(a h u last:S)f target r ev rec(gas:word 64):
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
prefix_target YbU[] (Yh f)=Some target ->
mapped h ->YG ev ->w2n rec+104<=w2n ev ->Ylv a ev rec u ->
eval u YGp=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->
reached(Yh f)h target u ->evaluate(target,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YT3 a last ev rec r \/
exists en mid,reached(Yh f)h Ybm en /\Yx en=Yx u /\
YDt u en /\Ya en(strlit "gas")gas /\Ylv a ev rec en /\
spendable en ev+w2n gas<=spendable a ev /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl last=Yl mid /\(exists v,r=Some(panSem.Return v)).
Proof.
intros Kind Cut M Fr Gap View Gas Budget Site Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YlHD a h u last f target r ev rec gas Kind Cut Mu Fr Gap View Gas Budget Site Run Flow)
as[Done|(pay & Pay & R & [(v & post & -> & Exec & Tail)|(ex & -> & Exec)])].
- now left.
- destruct(YgzO gas pay _ h u post Gas Pay(proj1 Mu)R Exec)
as(en & flag & mid & Reach & Data & Body & Frame & Started & Addr & Amount).
destruct(Yf2J a u en ev rec gas Data View Budget)as(V & B).
destruct(classic(flag=ValWord(n2w 1)))as[->|Reject].
+ right;pose proof(QCD.started_skip _ _ _(Started:Ya post(strlit "started")(n2w 1))Tail)as ->.
exists en,mid;exact(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj B(conj Body(conj Frame(ex_intro _ v eq_refl))))))))).
+ left;destruct V as(((Stack & Obs) & _) & Len).
exact(YgRG a en mid post last last ev rec flag gas v
(path_mapped _ _ _ _ M Reach)Fr Gap Stack Amount Obs Len B Body Reject Frame
(YP _ _ _ _ Exec Mu)Tail eq_refl).
- left;destruct(Yj3k gas pay _ h u last ex Gas Pay(proj1 Mu)R Exec)
as(en & mid & Reach & Data & Body & Frame & Amount).
destruct(Yf2J a u en ev rec gas Data View Budget)as((((Stack & Obs) & _ & Ga) & Len) & B).
change(YqH a(Yl last)ev rec);rewrite Frame.
exact(YhhM a en mid ev rec ex gas(path_mapped _ _ _ _ M Reach)Ga Fr Gap Stack Amount Obs Len B Body).
Qed.
End Qbip.

Module Qc2e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp QdxF QavU QasW Qaf6 QWp QSD QaHB QaAU QUK Qvg QaM1 QdxK Qbip Qas Qxq QmJ QjN QY QT QU Qb8 Qan Qga Qap QaZA Qbu Qgx QbQ Qaj QaD QLv QFp QQu Qkl QaM QQ Qa6 Qab Qai QJ Qac Qag Qaa QN QG Qbh QgS Qaz Qj3 QRJ Qaw.
Import Q8v.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YlHC input ctxt s0 k sys lower h op ev rec kb t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
Ydp s ev -> let body:=Yh f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YT3 s t ev rec r \/
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(before_mark YbU body,h)=(r,t)) \/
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
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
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
destruct Split as[Early|(u & last & Path & Site & Bind)];[right;now left|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YiUz s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)
as(a & b & c & d & gas & Val & Field & Budget).
pose proof(YiUA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as View.
destruct(Yd31 s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia)Site Bind Flow)
as[Done|(en & mid & Reach & Data & Addr & Amount & V & _ & Gen & Frame & Ret)].
- left;destruct Flow as[(v & ->)|(ex & ->)].
+ change(YlF s(Yl t)ev rec);rewrite Exit;exact Done.
+ change(YqH s(Yl t)ev rec);rewrite Exit;exact Done.
- right;right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
unfold spendable,Ybh,Yj;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End Loss.
End Qc2e.

Module QcjX.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbTw QbDq Qxq QT QbV Qbu QjR QeV QahO.
Open Scope N_scope.

Definition YbAN f:=YbAM f ||YGO f.
Lemma YhmA f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
value_prefix(evm_free Yeu)YbAN(after_access(before_mark YbU(Yh f0)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Lemma YhmE f:YbAN f=true ->f<>strlit "charge_gas" ->f<>strlit "charge_state_gas" ->Yeu f=true.
Proof.
intros N Diff State;unfold YbAN in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try contradiction;vm_compute;reflexivity.
- unfold YGO in N;apply Ymf in N.
assert(C:List.forallb Yeu YdWV=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _)C f N).
Qed.
End QcjX.

Module Qc2f.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb30 QbTw QeV Qaf Qao QJ Qac QN.
Open Scope N_scope.

Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Context(root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->Ycwi P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,
YJ site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate Yi.
Lemma Ylpn p:value_straight allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn[value_straight];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- destruct v;try discriminate 1.
intros _ s t err R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run.
+ injection E as -> ->;exact(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps).
+ exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))E
(Yfhi P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
- intros H s t err R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ _ At E)|exact(IHp2 B _ _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate 1.
intros H s t err R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
+ destruct(negb _)in E;discriminate E.
+ injection E as -> -> <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;auto).
refine(Data u _ _ _);[reflexivity|];refine(Fault m H _ s l body ls rt u err _ R Ps Enter Run);split;reflexivity.
- intros Q st t err Reach E Ps;apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.

Hypothesis Code:code start=Yi.
Lemma YgFp(mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free Yeu p=true)
p:value_prefix mark allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn[value_prefix]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(Yjh(q,st) (YN _ _ Code _ _ Reach) (Stop q Mark)_ _ E err eq_refl)end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail(Data st(set_var _ _ st)eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+ injection E as -> ->;exact(Ylpn _ A _ _ _(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps).
+ exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left))E
(Yfhi P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
End FaultPath.
End Qc2f.

Module QcIV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qazp QDj QaDU QaeS QEj Qaf6 QWp QarQ QSD QPW QbzZ QaAU QUK QWK QaAo Qa69 QcjX Qc2f QbTw QbDq QsI Qas Qxq QHj QY QT Qb8 Qga QZ Qap QbV Qbu Qij QaD QaV QTs Qp1 QatO QdN QxX QQ QjR QeV Qab QWu Q3J Qaf QJ Qag QN Qbh QgS QbRC Qam Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YlHI h f0 ev rec err x u p:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycdu s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(before_mark YbU(Yh f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix(evm_free Yeu)YbAN p=true ->
Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R & C);split.
- intros L Input;exact(YFZ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypn x0 z ev ->(Links ev x0 /\Tables x0 /\Yk1 s x0 ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x0 z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x0 z ev msg Saved(YOI x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,Ylv o ev rec x ->Ylv o ev rec y)).

assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte(Ly & Y & V);split.
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(YGW o y z ev rec E(V o View))].
unfold spendable,Ybh,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(YgFp I _ _ _ YbAN _ _(proj1 M) (evm_free Yeu) (fun _ A=>A)p Check x u err Visit Walk
(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros f Name site y args b ls rt z val Here At(Iy & Y & V)Enter Body.
unfold YbAN in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qbe.arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
unfold YbAM in Name;apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(YahM s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\Yk1 s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(YjI _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YuX _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(YazC _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(YbDT ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YbQc _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+ destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybh,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(Yrs y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
* exact(Yby2 s bs tx msg fence first ev rec a Fr Gap Hand
(fun w=>Links ev w /\Tables w /\Yk1 s w ev msg)Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
* split.
-- exact(N.le_trans _ _ _(YcbG y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y).
-- intros o View;destruct(V o View)as(Rj & Len);split.
++ exact(Ybcs _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++ refine(Yrs y z ev Len _).
destruct Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 My)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K' & Fw).
unfold Yj;apply(YF7(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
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
End Loss.
End QcIV.

Module Qc2g.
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
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YlHF start kb h op ev rec t err:
let f0:=Yaz op in let body:=Yh f0 in let pre:=before_mark YbU body in
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycdu s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->

Ydp s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->YqH s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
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
pose proof(Yfhg s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(YlHI s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _
Mh Fr Gap Stack Before After Writers Site Body(YhmA f0 Kind)V)as(_ & J & Keep).
destruct(YbBy _ _ _ _ _ Init)as(y & Eval & Same).
change(YqH s(Yl t)ev rec);rewrite Exit;apply(Final last).
+ apply Keep;apply(YGW s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
assert(Check:Yj7 YqI(effect_function Yae0 5)(YcEZ f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YapP _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I).
+ transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite <-Same.
exact(YcLa h y _ ev _(Ydd6 f0 Kind)Mh Fr E Eval Logic.I).
Qed.
End Loss.
End Qc2g.

Module QdxL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp Qaf6 QWp QSD QaHB QaAU QUK Qvg Qc2e QaM1 Qc2g Qcbe Qas Qxq QmJ QT QU Qb8 Qan Qga Qap QaZA Qgx QbQ Qaj QaD Qkl QaM QQ Qa6 Qab Qai QJ Qac Qag Qaa QN QG QgS Qaz Qj3 Qaw.
Import Q8v.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YlHQ input ctxt s0 k sys lower h op ev rec kb t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
Ydp s ev -> let body:=Yh f0 in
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
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
destruct(YlHC s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len Run Flow)as[Done|[(ex & -> & Early)|Launch]].
- now left.
- left.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(Yd32 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
exact(YlHF s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t ex
Op H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Writers Len Early).
- now right.
Qed.
End Loss.
End QdxL.

Module QcIW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q8v QcHy Qaf6 QWp QSD Qaw8 QayA QaAU QUK Qvg Quw Qci Qas Qxq QT Qb8 Qan Qap QaE Qgx QbQ Qaj QaD Qkl QaM QQ Qa6 Qab Qai QJ Qac Qag Qaa QN QG Qaz Qj3 Qaw.
Import QeD Qci0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yfhf input ctxt s0 k sys lower h op ev rec kb target u en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
let body:=Yh f0 in
caller_path YbU target u body h ->reached body h Ybm en ->
Yx en=Yx u ->YDt u en ->Yzd en.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap body Path Site Data Addr.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Same).
refine(Y1b _ _ _ _ _ _ Exec Site Same(eq_trans Data(eq_sym Same))Addr _).
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
destruct(YdPG s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Handler U P Time Floor Order Op H Exec Logic.I
Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)
as(((((Pres & _) & ((Carry & _) & _) & (Ix & OrderPre & Marks) & Cells) & _) & _) & _).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo L
(Carry L Rows) (proj1 Ix)OrderPre Marks)as(TablesPre & Journal).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(YWw h pre u ev f0 target bs pl rows n bo arr tx log builder msg fence first _
(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))Fr _ Path TablesPre Journal _).
- unfold f0;destruct Op as[->| ->];[now left|now right].
- change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack)).
- exact(YXZ s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed
Target Cells Pres).
Qed.
End Loss.
End QcIW.

Module Qcbf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp Qaf6 QWp QSD QaHB QaAU QUK Qvg Qc2e QaM1 Qc2g Qcbe Qas Qxq QmJ QT QU Qb8 Qan Qga Qap QaZA Qgx QbQ Qaj QaD Qkl QaM QQ Qa6 Qab Qai QJ Qac Qag Qaa QN QG QgS Qaz Qj3 Qaw.
Import Q8v.
Import QdxL QcIW QaVq Qa1a Qa7b Qa7a QasW QfO QbZ.
Import QeD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YlHK input ctxt s0 k sys lower h op ev rec kb t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->
Ydp s ev -> let body:=Yh f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YT3 s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
destruct(YlHQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Run Flow)
as[Done|(u & target & a & b & c & d & gas & en & mid & Path & _ & _ & Hit & Data & Addr & Arg &
(((StackEn & Obs) & _ & Ga) & Align) & Credit & Body & Frame & v & ->)];[exact Done|].
pose proof(Yfhf s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path Hit Data Addr)as Rows.
pose proof(Yn _ _ _ _ _ _ Handler Hit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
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
End Loss.
End Qcbf.
