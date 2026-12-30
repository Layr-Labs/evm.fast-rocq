From Candidate Require Import ProofBatch0036 ProofBatch0105 ProofBatch0000 ProofBatch0023 ProofBatch0066 ProofBatch0058 ProofBatch0016 ProofBatch0004 ProofBatch0022 ProofBatch0009 ProofBatch0054 ProofBatch0007 ProofBatch0014 ProofBatch0005 ProofBatch0077 ProofBatch0085 ProofBatch0003 ProofBatch0027 ProofBatch0056 ProofBatch0107 ProofBatch0082 ProofBatch0094 ProofBatch0081 ProofBatch0083 ProofBatch0013 ProofBatch0092 ProofBatch0106 ProofBatch0078 ProofBatch0093 ProofBatch0080 ProofBatch0099 ProofBatch0089 ProofBatch0090 ProofBatch0035 ProofBatch0019 ProofBatch0006 ProofBatch0057 ProofBatch0055 ProofBatch0042 ProofBatch0015 ProofBatch0047 ProofBatch0098 ProofBatch0097 ProofBatch0067 ProofBatch0101 ProofBatch0102 ProofBatch0103 ProofBatch0084 ProofBatch0026 ProofBatch0018 ProofBatch0012 ProofBatch0037 ProofBatch0046 ProofBatch0095 ProofBatch0091 ProofBatch0086 ProofBatch0045 ProofBatch0001 ProofBatch0096 ProofBatch0070 ProofBatch0063 ProofBatch0062 ProofBatch0024 ProofBatch0072 ProofBatch0041 ProofBatch0088 ProofBatch0065 ProofBatch0064 ProofBatch0079 ProofBatch0100 ProofBatch0075 ProofBatch0043 ProofBatch0073 ProofBatch0033 ProofBatch0020 ProofBatch0028 ProofBatch0011 ProofBatch0044 ProofBatch0034 ProofBatch0008 ProofBatch0059 ProofBatch0030 ProofBatch0074 ProofBatch0038 ProofBatch0052 ProofBatch0039 ProofBatch0053 ProofBatch0051 ProofBatch0071 ProofBatch0050 ProofBatch0029 ProofBatch0040 ProofBatch0069 ProofBatch0049.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qa8A.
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
Import QTS QaIv QasW QT QU Qeq QeO Qgw QpG Qga QaK QZ QbF Qap QaE Qgx QQ Qbp QaH QJ Qac Q7B QiU QN QEZ Qay QgS QhH.
Import QbjW.
Import Qa0a Qa7 QY.
Import QyZ QbS.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Import QavU QatA Qc2z QaGf Qbul Qt3 Qkv Q06 Qf7 Qad QqM QbS Qcc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb8.
Definition Y2P(t:S)ev rec :=
Yb5C t ev rec /\ (YD t ev ->Yaw t ev rec) /\
(~YD t ev ->forall base stack tail,nested_frames base stack((ev,rec)::tail) ->YaJa(memory t)ev rec tail=true).

Definition YZt(a y:S)ev :=
forall p,YdW a ev p ->scratchStart<=w2n p ->memory y p=memory a p.

Definition YdC2(s t:S)ev rec :=
YlF s t ev rec /\ Y2P t ev rec /\ YZt s t ev /\ (~YD t ev ->~YGE t).
Definition YcVM(s t:S):Prop :=
Yq6 t /\ forall ev rec tail,YaK s ev rec tail ->YdC2 s t ev rec.

Theorem YjpW op main(start a out:S)ev rec tail root stack hp:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YtC a ev rec tail ->Yq6 a ->Yo a hp ->scratchStart<=w2n rec ->
List.In op[240;241;242;244;245;250] ->
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
YlF a y ev rec /\Y2P y ev rec /\YZt a y ev /\(~YD y ev ->~YGE y /\Y8D y)) ->
(forall h y exn,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
YqH a y ev rec /\Y2P y ev rec /\YZt a y ev) ->
evaluate(Yz,a)=(None,out) ->Yq6 out /\YdC2 a out ev rec.
Proof.
intros C N Pack Old Hp Low Kind Site Fetch M Fe Gap Success Failed Call.
enough(Aux:Y2P out ev rec /\YZt a out ev /\ (~YD out ev ->~YGE out /\Y8D out)).
{ destruct Aux as(Placed & Aux).
pose proof(YbBM op main start a out ev rec Kind Site Fetch M Fe Gap
(fun h y r V E R=>proj1(Success h y r V E R))
(fun h y ex V E R=>proj1(Failed h y ex V E R))Call)as Meter.
exact(conj(YjTS a out ev rec tail root stack C N Pack Old Meter(proj1 Aux) (proj2 Aux))
(conj Meter(conj Placed(conj(proj1 Aux)(fun Lost=>proj1(proj2 Aux Lost)))))). }
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:Y9D op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YaIM op Valid))as Fn.
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(YyM main start en z op _ _ rv(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(Y2P(Yl z)ev rec /\YZt a(Yl z)ev /\ (~YD(Yl z)ev ->~YGE(Yl z) /\Y8D(Yl z))).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
- destruct(YyL main start en z op _ _ exn(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:YqH a z ev rec /\Y2P z ev rec /\YZt a z ev).
{ change(YqH a(Yl z)ev rec /\Y2P(Yl z)ev rec /\YZt a(Yl z)ev).
rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Bad & ((l & Pl & Slot) & Still & _) & Keep).
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(Y2P(Yl out)ev rec /\YZt a(Yl out)ev /\ (~YD(Yl out)ev ->~YGE(Yl out) /\Y8D(Yl out))).
rewrite End;split.
{ change(Y2P u ev rec).
split.
2:{ split.
2:{ intro No;apply False_ind;apply No;unfold YD;rewrite Keys by(now left);exact Ez. }
intros _;exact(Y5s entry u ev rec err v Mz Fe Gap(Still Ez)Arg Exec). }
assert(Same:forall i,List.In i[8;88;232] ->Yj u ev i=Yj z ev i).
{ intros i I;unfold Yj;apply Words;split.
- intros off Off SameAddr;apply Ydg in SameAddr;change(dimword 64)with 18446744073709551616 in *;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap). }
split.
+ intros p Own High;rewrite <-(Keep p Own High);apply Words.
exact(YaMR a ev rec hp p(Yev a ev rec(proj1 Pack))Fe Hp Low Own).
+ intros No;exfalso;apply No;change(YD u ev);unfold YD.
rewrite Keys by(now left);exact Ez.
Qed.
End Qa8A.

Module Qdyt.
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

Import Qa67 QoW Qqx QbG2 QaSD QavU QbYv QasW Qr2 Q1H QiF QhR QSD Qtj Qcbc Qcbf Q4v Qvg QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QaD Qpb QbE Qkl Qa5 QQ QaQ Qa6 Qcy Qab Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaz Qaw.
Import Qcbh Qcbi Qa9J Q8y QEr QaM1 Q0F Qa5J Qazp Qgx Qpx.
Import Qb8 QbQ Qga Qbp.
Import Qcbj Qa8A QatA Qbul QaGf Qa8r Qcc QbS Qt3 Qad QeX QeJ Qfq Qkv.
Import QbjW.
Import Qa0a.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YjTr lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
G x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Y7 x ->Yln x ->Yq6 x ->
YSr(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybj(Ya2(dec_clock x))pc) ->
reached YU(dec_clock x)Yz en ->Yl en=Yl x ->
List.In(w2n b)[240;241;242;244;245;250] ->
YaK x ev rec tail ->Yab x ev ->
reached Yz en(Yh(Yaz(w2n b)))h ->
Yl h=Yl en ->evaluate(Yh(Yaz(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
Y2P z ev rec /\YZt en z ev /\(~YD z ev ->~YGE z /\Y8D z)) ->
YcVM x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena
(base & credit & (_ & e & q & A & _ & Al & _) & _)Old
(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End)Rule.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buffer & _).
pose proof(proj1 Live)as(E & R & _).
unfold YD in E,A;rewrite E in A;injection A as <-.
assert(C:YaK x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l & X) & _).
pose proof(Yhz x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof Arena as(hp & fp & sp & (Hp & _) & _).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys
(Yn _ _ _ _ _ _ Path(Ycf head x Pr)))).
enough(Facts:Yq6 u /\YdC2 en u ev rec).
{ split;[exact(Yaw7 u y End(proj1 Facts))|].
intros e2 r2 rest(E2 & R2 & _).
rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
change(YdC2(Yl x)(Yl y)ev rec);rewrite End;exact(proj2 Facts). }
refine(YjpW(w2n b)Yz en en u ev rec tail root stack hp
(conj E(conj R(Yim x en ev rec _ eq_refl Spill)))Nest(proj1(proj2 Xe))
(Yaw7 x en eq_refl Old)Hp(Ycz x ev rec Live)Bytes
(reached_root _ _)Fetch Mx Fr Gap _ _ Call).
all:intros h z v Hit H Body;
pose proof(YeEi start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out;
pose proof(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body)as Keep.
- exact(conj Out(Keep(or_introl(ex_intro _ v eq_refl)))).
- destruct(Keep(or_intror(ex_intro _ v eq_refl)))as(Pl & Hot & _).
exact(conj(Out eq_refl)(conj Pl Hot)).
Qed.
End Cleanup.
End Qdyt.

Module QbpR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QbKm Qa4n Q1H Qpx Qbpy Qbgl Qa8r QGm Qbnw Qave Qa5w Qvg QaQy QaIu QaRc QcaY QY Qf7 Qcc QaE QQ QTj QeX Qbh.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YcuG(s t:S)p:Prop:=
Yj t p 88<>Yj s p 88 \/Yj t p 136<>Yj s p 136 \/
(exists tab i,Yj s p 136=panSem.Word tab /\List.In i[32;40;48;80] /\Yj t tab i<>Yj s tab i) \/
(exists l i,Yj s p 88=panSem.Word l /\List.In i[0;16] /\Yj t l i<>Yj s l i).

Lemma Yf6i(s t:S)p prev bs pl tx msg fence first:
Ycn s bs tx msg fence first[(p,prev)] ->Ycp s p prev ->
Yjs s bs tx msg fence first p ->~YH6 s p msg ->
(Y8s t p msg ->cache_step s t pl bs msg) ->YH6 t p msg ->YcuG s t p.
Proof.
intros Single Pk Log Clear Step Bad.
apply NNPP;intro No.
pose proof Pk as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(L:Yj t p 88=Yj s p 88)by(apply NNPP;intro N;apply No;now left).
assert(T:Yj t p 136=Yj s p 136)by(apply NNPP;intro N;apply No;right;now left).
assert(D:forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i).
{ intros i I;apply NNPP;intro N;apply No;right;right;left;exists tab,i;auto. }
assert(V:forall l i,Yj s p 88=panSem.Word l ->List.In i[0;16] ->Yj t l i=Yj s l i).
{ intros l i Sl I;apply NNPP;intro N;apply No;right;right;right;exists l,i;auto. }
destruct Bad as[Conflict|(l & Sl & Tiny)].
- destruct(Step Conflict)as(hp & ws & item & next & Ptr & Live & Loc & Carry & New).
refine(YbDs s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc
(fun C=>Clear(or_introl C))Carry New _ Conflict).
intros b len[Seg|(l & cap & Sl & Data & Size & Rest)].
+ left;exact(YAS s t p tab b len Name T D Seg).
+ right;exists l,cap;rewrite L in Sl;rewrite V in Data,Size by(cbn;auto);auto.
- rewrite L in Sl;rewrite V in Tiny by(cbn;auto);apply Clear;right;exists l;auto.
Qed.

Definition Yadm(s t:S)pl bs p:Prop:=
Yaz3 s t pl bs \/YcuG s t p \/
(~YD s p /\forall r,~YwV s r p).

Theorem YdC1 start(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb p:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yw0 s msg ->YH6 t p msg ->Yadm s t pl bs p.
Proof.
intros EqWs Cs(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain)
Read((Logs & _) & Clean & Capacity)Clear Loss.
destruct(classic(Yaz3 s t pl bs))as[Change|No];[now left|right].
assert(Step:Y8s t p msg ->cache_step s t pl bs msg).
{ intros(w & next & _ & _ & _ & _ & New & _).
destruct Cs as(ws & item & _ & _ & PW & Placed & Loc & (Cache & _) & _).
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
rewrite EqWs,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold Yj in At;rewrite Id in At;injection At as ->.
assert(Same:item=next).
{ apply(YaGD s t ws item next Cache New).
intro Ch;apply No;exists ws,item;auto 8. }
subst next;exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
assert(C:YaK s e top tail)by exact(conj Act(conj Cur Spill)).
destruct(Full e top tail C)as((l & _ & (Active & Tf & _) & _) & _).
destruct(Chain e top tail C)as(owns & T & R).
destruct(classic(YD s p))as[A|Not].
- left;unfold YD in Act,A;rewrite Act in A;injection A as <-.
refine(Yf6i s t e top bs pl tx msg fence first _ Active(Logs e Act)_ Step Loss).
+ exists owns;split;[exact T|];intros q v[Eq|[]];injection Eq as <- <-;apply R with(r:=top);now left.
+ intros[Bad|(v & V & Tiny)];[exact(Clean e Act Bad)|].
destruct Active as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (u & d & _ & _ & Sl & (D & _) & _) & _).
rewrite V in Sl;injection Sl as <-;exact(Capacity e Act v d V D Tiny).
- destruct(classic(exists r,YwV s r p))as[(r & Park)|None].
2:{ right;split;[exact Not|intros r H;apply None;now exists r]. }
left;pose proof Park as(ev & rec & fs & (A & B & Ch) & Edge).
unfold YD in Act;rewrite Act in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(Ylb s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(Yatz root stack e top fs r p N Edge)as(prev & I & _).
refine(Yf6i s t p prev bs pl tx msg fence first _(Tf p prev I)
(proj2(proj2(proj1(Read r p Park)))) (Clear r p Park)Step Loss).
exists owns;split;[exact T|];intros q v[E|[]];injection E as <- <-;apply R with(r:=prev);now right.
Qed.

Lemma Yh2b(start a y:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r0 p:
mapped a ->YSr(dec_clock a)y ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
YuN start a bs tx msg fence first ->YSq bs tx msg fence first a ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj a bs pl rows n bo arr tx log buf address msg fence first lo ->
Yw0 a msg ->YwV y r0 p ->YH6 y p msg ->
Yxq(dec_clock a)y(fun _ h t _=>
YwV t r0 p /\YH6 t p msg /\YVg h t pl bs msg r0 p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm a t pl bs p).
Proof.
intros M Launch Post Res Saved Cs Good Clear Edge Loss.
destruct(Ylrr start a y bs pl rows n bo arr tx log buf address msg fence first lo r0 p
M Launch Post Res Saved Clear Edge Loss)
as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & (Park & Damage & Writer & Eq) & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj(conj Park(conj Damage(conj Writer(conj Eq _))))Suffix))))))))).
refine(YdC1 start a t bs pl rows n bo arr tx log buf address msg fence first lo kb p _ Cs Res Saved Good Clear Damage).
rewrite Eq,(f_equal globals En:globals h=globals a);reflexivity.
Qed.
End QbpR.

Module QbPd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma QbpR Qave Qa5w QaIu QaIQ QY QZ Qap Qf7 Qcc QbS Qbh QnQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfNM(s t:S)p:Prop:=
Yj t p 136<>Yj s p 136 \/
exists tab i,Yj s p 136=panSem.Word tab /\List.In i[32;40;48;80] /\Yj t tab i<>Yj s tab i.

Lemma YdIr(s t:S)ev p prev:
YoX s t ev ->YG p ->w2n ev+280<=w2n prev ->
Ycp s p prev ->~YcuG s t p.
Proof.
intros Hi(_ & Roof & _)Gap(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _).
specialize(Above l L).
change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros[Bad|[Bad|[(u & i & U & I & Bad)|(u & i & U & I & Bad)]]].
- apply Bad;apply High;lia.
- apply Bad;apply High;lia.
- rewrite Tab in U;injection U as <-;apply Bad;apply High;cbn in I;lia.
- rewrite L in U;injection U as <-;apply Bad;apply High;cbn in I;lia.
Qed.

Lemma YgI6(s t:S)ev rec tail root stack child next r p pl bs:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YxP s tail ->
YaK t child next((ev,rec)::tail) ->YzL s t ev rec ->
YwV t r p ->Yadm s t pl bs p ->
Yaz3 s t pl bs \/ (r=next /\p=ev /\YfNM s t ev).
Proof.
intros C N Full(Act & Cur & Spill) (Hi & _ & Log & Slots)
(ch & cr & rest & (A & B & Sp) & Edge) [Cache|Damage];[now left|right].
rewrite Act in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(Ylb t child next _ Spill _ Sp)as Same;injection Same as <-.
destruct Edge as[Eq|Older].
- injection Eq as <- <-;split;[reflexivity|split;[reflexivity|]].
destruct Damage as[[Bad|[Tab|[Cell|(l & i & L & I & Lost)]]]|(No & _)].
+ exfalso;apply Bad;apply Slots;now left.
+ now left.
+ now right.
+ exfalso;apply Lost;apply(Log l L);cbn in I;lia.
+ exact(False_rect _(No(proj1 C))).
- exfalso;destruct Damage as[Change|(_ & No)].
+ destruct(Yatz root stack ev rec tail r p N Older)as(prev & I & _).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap & Fr).
exact(YdIr s t ev p prev Hi Fr Gap(Full p prev I)Change).
+ apply(No r);exists ev,rec,tail;auto.
Qed.
End QbPd.

Module QbrL.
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
Import QaVm QcaA QbjP QY Qkw Qa2 Qb8 QcK QcW QZ QbF Qap QaE QR8 QsY QQ QiP QgB QoL Qab Qbq QoB QkT QJ Qac Qag QiX Qj4 Qaa QN QG Qj3 QPe Qaw.
Import QbjW QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YdOC input ctxt s0 k(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->YlW s ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Y8D t /\~YD t ev /\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:Ybd s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yi9 ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YdUU s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(Q:YiL entry msg).
{ exact(YalH site entry msg(w2n msg)Room(N.le_refl _)(Yzc site entry Msite Men)HighCell(Qt Quiet)). }
destruct(Yb7u input ctxt s0 k entry final child cr msg out D
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive & CurF & Watch & _).
split.
{ refine(YeT6 entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yj;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YD in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as <-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yq in H by lia;lia.
Qed.

Lemma Yb7y input ctxt s0 k(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->YlW s ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
exact(proj2(proj2(YdOC input ctxt s0 k s t ev rec D Root Ms Ga Fr0 Gap0 Stack Quiet Run))).
Qed.
End QbrL.

Module Qcbn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qart QbPd QaIP QaEf QeJ QZ QbS QqM Qag QN Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yg5K(s pre en t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
Yx pre=Yx en ->
(forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory en a) ->~YfNM s t ev.
Proof.
intros Nest X Hp Hi Ok Data Upper.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Packet:forall a,YdW s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(Y4g s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls & _ & Cell).
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }

pose proof(proj1(proj1(proj2 X)))as(tab & k & nod & ord & cap & size & stride & Tab & _ &
(A & B & C & D & E) & _ & Above & _).
destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall a,YdW s ev a ->w2n rec<=w2n a ->w2n a<=w2n ev+136 ->
scratchStart<=w2n a ->memory t a=memory s a).
{ intros a Own Low High F.
rewrite(Upper a Low),<-(f_equal fst Data:memory pre=memory en);[exact(Packet a Own F)|].
intros i I Eq;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;cbn in I;lia).
cbn in I;lia. }
intros[Lost|(u & i & U & I & Lost)].
- apply Lost;apply Keep.
+ left;exists tab;split;[exact Tab|right;now left].
+ rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Tab in U;injection U as <-.
assert(Small:i<=80)by(cbn in I;lia).
assert(Off:w2n(tab+n2w i)%w=w2n tab+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply Lost;apply Keep;try lia.
left;exists tab;split;[exact Tab|right;right;left;lia].
Qed.
End Qcbn.

Module QbYz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QcH QaG0 Qbgl QaIP Qvg QaQy QaRc QaIQ Qb8 Qcc QaE Qkv Qag QTj Qbh.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeSw(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yw0 s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaw s ev rec ->Yaw pre ev rec ->
YzL s pre ev rec ->
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->
Yw0 t msg.
Proof.
intros(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain)Read Clear
(ws & item & L & _ & _ & _ & Loc & Prefix & _) ((A & C & _) & _) ((Et & Ct & _) & _)Up(_ & _ & Cache)
Eq D B r p(e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge)Loss.
unfold YD in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
pose proof(f_equal snd Eq:globals pre=globals t)as G.
pose proof(f_equal fst Eq:memory pre=memory t)as Mem.
rewrite G in Et,Ct;rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:YaK s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Y4I s pre ev rec tail root stack Cs N Up)as U.
pose proof(Yim pre t ev rec _(eq_sym Mem)U)as V.
pose proof(Ylb t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp & Ptr & _).
pose proof(Yqb pre t ws item(proj1(Cache ws item kb Prefix)) (eq_sym Eq)D B)as New.
refine(Yfci s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge _
(Chain ev rec tail Cs)Read Clear Ptr Live Loc _ New Loss).
- intros q High;rewrite <-Mem;exact(proj1 Up q High).
- intros X Away _;exact Away.
Qed.
End QbYz.

Module QbYA.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QHv QY Qb8 QbS QxF Qbh QyZ.
Open Scope N_scope.
Import ListNotations.

Lemma YdMF {F} (s t:state 64 F)ev rec tail base stack:
nested_frames base stack((ev,rec)::tail) ->Yaw s ev rec ->
Yh3 s ev ->
(forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i) ->
YaJa(memory t)ev rec tail=true.
Proof.
intros Nest((E & _ & _ & b & h & c & fp & top & B & H & C & Size & Lim & Floor & Gap & _) &
(b' & c' & ptr & B' & C' & _ & Bound & Side) & _)Fits Keep.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-.
unfold Yh3,Ybh in Fits;rewrite H,C in Fits;cbn in Fits.
rewrite <-(Keep 8 ltac:(cbn;auto))in B.
rewrite <-(Keep 16 ltac:(cbn;auto))in H.
rewrite <-(Keep 232 ltac:(cbn;auto))in C.
unfold YaJa;apply Bool.andb_true_iff;split.
- exact(proj2(proj2(Yd8k t base stack ev rec tail b h c ptr Nest B H C Gap Side Size Lim Bound))(proj1 Fits)).
- apply N.leb_le;change(scratchStart<=w2n(theWord(Yj t ev 8)));rewrite B;exact Floor.
Qed.
End QbYA.

Module QbDs.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QjB QDj Qa05 QaDB Qf3 Q1H QaUz QPW QaEf Qvg Qas QeJ Qp7 QatP QoU QZ Qap QaE QaD QhE QbS Qbp QqM QeX QaR QN Qart Qel QWz.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Import Qad Qa8A QaIP QatA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma YbHk:
Yrj pre t ev ->YZt s t ev /\YD t ev.
Proof.
intros Tail.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\YD t ev).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1 Ok rec x Fr Gap Cls Hand Cell))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yf18:
(forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->YZt s t ev.
Proof.
intros Upper q Own High.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
destruct(Y4g s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_ & Hand & _ & Low & _).
rewrite Upper by(first[exact Low|intros i I;apply Away;cbn in I|-*;tauto]).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))).
Qed.
End Prefix.
End QbDs.

Module QbjX.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QjB QDj Qa05 QaDB Qf3 Q1H QaUz QPW QaEf Qvg Qas QeJ Qp7 QatP QoU QZ Qap QaE QaD QhE QbS Qbp QqM QeX QaR QN Qart Qel QWz.
Import QbYA QxF Qb8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Import Qad Qa8A QaIP QatA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QY QOF Qk5 Qa0a QLW.
Lemma YcFq(s t:S)ev rec tail l:
YG ev ->w2n rec+104<=w2n ev ->xinv ev rec tail l s ->
(forall a,Yel ev rec a ->Yen ev rec a ->
(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->
cellP s ev rec a(memory s a) ->cellP t ev rec a(memory s a)) ->
YZt s t ev ->Y2P t ev rec.
Proof.
intros Fr Gap(Stack & (Full & _) & Pl & L)Watch Keep.
destruct Fr as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Full as(tab & keys & nodes & ord & cap & size & stride & Name & _ &
(Ord & Node & Keys & Low & _) & (log & data & count & lim & Log & _ & _ & Fit & _) & Bound & Before & _).
rewrite L in Log;injection Log as <-.
specialize(Before l L).
assert(H:w2n rec+104<=w2n l)by lia.
assert(Slot:Yj t ev 88=panSem.Word l).
{ unfold Yj;rewrite Keep;[exact L|left;exists tab;split;[exact Name|now left]|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Window:forall a,w2n rec+104<=w2n a ->w2n a+8<=w2n l+24 ->cellP t ev rec a(memory s a)).
{ intros a A B.
assert(Dist:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I Eq;subst a;rewrite Yq in B by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply Watch.
- unfold Yel,Yls,YKO;repeat split;try lia;
try(apply Dist;lia);intros i I;apply Dist;cbn[List.In]in I;intuition lia.
- split;[intros i I;apply Dist;cbn[List.In]in I;intuition lia|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Dist;unfold Yjf in I;cbn[List.In]in I;intuition lia.
- split;[exact Stack|split;[|reflexivity]].
intros base c Bb Cc;specialize(Pl base c Bb Cc);lia. }
split.
2:{ pose proof(proj1(Window l H ltac:(lia)))as Live;split;[intros _;exact Live|intro No;exfalso;exact(No(proj1(proj1 Live)))]. }
exists l;split;[|exact Slot].
intros base c Bb Cc.
destruct(Window l H ltac:(lia))as(((_ & _ & _ & b & height & limit & fp & top & W & _ & V & _ & Size & _) &
(bb & cc & sp & B0 & C0 & _ & _ & Side) & _) & _).
rewrite Bb in B0,W;rewrite Cc in C0,V;injection B0 as <-;injection W as <-;injection C0 as <-;injection V as <-.
destruct Side as[Below|Above];[right;lia|].
destruct(N.le_gt_cases(w2n base) (w2n l+16))as[In|After].
- pose proof(proj1(proj2(Window base Above ltac:(lia)))base c Bb Cc);lia.
- assert(F:w2n(l+n2w 16)%w=w2n l+16)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1(proj2(Window(l+n2w 16)%w ltac:(lia)ltac:(lia)))base c Bb Cc);lia.
Qed.

Import QbDs Qa7.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.


Lemma YdRd:
Yrj pre t ev ->Y2P t ev rec.
Proof.
intros Tail.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
refine(YcFq s t ev rec tail l Fr Gap X _(proj1(YbHk s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp N0 X Hp Hi Ok Tail))).
intros a Clear Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec a Fr Gap Clear Away(proj1 Ok rec a Fr Gap Clear Hand Cell)))).
Qed.

Lemma YgIe:
Yaw pre ev rec ->Yh3 pre ev ->
~YD t ev ->
(forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->
Y2P t ev rec.
Proof.
intros Live Fit Diff Upper.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
assert(Mid:YZt s pre ev).
{ intros q Own High.
destruct(YDs s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_ & Hand & _ & Low & _).
destruct(Y4g s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))). }
destruct(YcFq s pre ev rec tail l Fr Gap X
(fun a Cls Hand _ Cell=>proj2(proj1 Ok rec a Fr Gap Cls Hand Cell))Mid)as((v & P & V) & _).
assert(Same:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yj t ev i=Yj pre ev i).
{ intros i B A D E;unfold Yj;apply Upper.
- destruct Fr as(_ & R & _);change scratchEnd with 2965299200 in R.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j J Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[List.In]in J;intuition lia. }
split.
2:{ split;[contradiction|]. intros _ base st older Nest.
apply(QbYA.YdMF pre t ev rec older base st Nest Live Fit).
intros i I;apply Same;cbn[List.In]in I;intuition lia. }
exists v;split;[|rewrite Same by lia;exact V].
intros b c B C;rewrite Same in B,C by lia;exact(P b c B C).
Qed.
End Prefix.
End QbjX.

Module Qc2A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr Qa4m QaEf Q4k QCD QXH QatA Qbcd QbwE QT QU QaK Qap QaE Qgx QbK QaM QQ QbZ QjR Qbp Qab Qai QaH QoB QaaR QJ Qac Qag QkZ QiU Qaa QN QG Qay Qj3 QzG.
Import QbjW.
Import QbjX Qa0a.
Import QxF.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbDs Qa8A QbrL QaIP Qart Qb8 QbS Qad QeJ QbOO Qaj QZ Qaw QhE QqM.

Lemma Yf19 input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh f)h ->lower<=clock t ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(YdN(Yh f),h)=(rr,pre) ->YaU rr ->
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall pre,evaluate(YdN(Yh f),h)=(None,pre) ->Yh3 pre ev) ->
evaluate(Yh f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
Y2P t ev rec /\YZt s t ev /\(~YD t ev ->~YGE t /\Y8D t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre(en:S)rr,evaluate(YdN(Yh f),h)=(rr,pre) ->YaU rr ->
Yx pre=Yx en ->Yaw en ev rec).
{ intros pre en rr Pre L Data.
apply(Yei pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QqM.YdW s ev(ev+n2w 88)%w)as Own.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(Y4g s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(YdN(Yh f),h)=(rr,pre) ->YaU rr ->
Yrj pre t ev ->Y2P t ev rec /\YZt s t ev /\(~YD t ev ->~YGE t /\Y8D t)).
{ intros pre rr Pre L Tail.
destruct(YbHk s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K & E).
split;[exact(YdRd s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybm en ->
evaluate(Ybm,en)=(rr,mid) ->Y7 en).
{ intros en mid rr R Eval.
pose proof(Ya4 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f))=fst(Yj9(YnY op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target Yhe[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f)))QCD.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as[(value & ->)|(exn & ->)].
- destruct(Yafs op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A & Cur & (empty & Empty) & _).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ refine(Reject pre None Prefix Logic.I _).
exact(YaY2 h pre en mid post fin t f ev flag value Mh Prefix Data R
(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(Yn _ _ _ _ _ _ Hit R)as Reach.
split.
+ refine(YgIe s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I) (Stack pre pre None Prefix Logic.I eq_refl) (RoomFit pre Prefix)_ _).
{ unfold YD;rewrite(f_equal globals Eq:globals t=globals mid);exact(proj1(proj2(YdOC input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(Yb7y input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
+ split.
* refine(Yf18 s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(Yb7y input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
* intros _;split;[|exact(YeUd mid t(f_equal(@Yx _)Eq) (proj1(YdOC input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E)))];intro Bad.
pose proof Arena as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
refine(YgIL input ctxt s0 k en mid ev rec[]D Reach A Arena
(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _)) (or_introl Q)E
(Ybh1 t mid(f_equal(@Yx _)Eq)Bad)).
intros a I;inversion I.
- destruct(Yacn op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre & en & mid & Prefix & Data & R & Q & E & F)].
+ exact(Reject t _ Early eq_refl(YWC t ev)).
+ pose proof(proj1(Stack pre en None Prefix Logic.I Data))as(A & Cur & Empty & _).
exact(Reject pre None Prefix Logic.I(Ybar h pre en mid t f ev exn Mh Prefix Data R A Empty(Ga en mid _ R E)E F)).
Qed.
End Qc2A.

Module QbTy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QvN QaaU QbGS QCE Qvg Qas QaD Qad.
Open Scope N_scope.

Lemma YcnF {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
fresh_step x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After(hp & stop & Frame & Keys & Hi) (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_ & _ & _ & top & _ & _ & _ & (Ht & _ & _ & BT & TF & FM & MF & FH & _) & _).
unfold Yo in H,Ht;rewrite H in Ht;injection Ht as <-.
apply(YgX x y ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(YcKn x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(Yv0 x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End QbTy.

Module QcuU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWp QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeX2 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(Yb8j input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target & Addr & Mode).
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
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(Yg5Y address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After(Yei x en ev rec eq_refl St)RM C Idx Order Addr Mode Run
(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End QcuU.

Module Qcj2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QbpH QPb QKJ Qaqy QWK QaAo Qxl QY QT Qnv Qel QcK QZ Qap QaF QbV QaE QbQ QhE Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab QCg Qao Qbv Qag QbA Qj6 QkZ QxF QN Qam Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Lemma YfZc(x z:state 64 F)dst val r:
YuS[72;184]dst val=true ->YD x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->YaU r ->Yh3 x ev ->Yh3 z ev.
Proof.
intros Sq Ev Run Flow Fits.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

apply(YXB x z ev Fits);intros j J;unfold Yj;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.

Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x /\Yh3 x ev).

Lemma entry_transfer:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

intros x z E D B(Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I).
Qed.

Theorem YfCx(e:state 64 F)stmt bnd extra special suffix:
Yj7 special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Inv site f args) ->
(forall q,special q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdX stmt e Inv q) ->
YdX stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base & Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(YXB x z ev Fits);intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(Yzp _ e Inv T0 _(Yoq _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as((Ix & W) & Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcE f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YahD _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
2:{ subst f;apply(YXB x z ev Fits);intros i I;unfold Yj.
apply(Ya2W x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);
intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
split;[split|apply Step;rewrite Chg;reflexivity].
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
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
2:{ subst f;exact(YgD7 x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
split;[split|apply Step;rewrite Pop;reflexivity].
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
2:{ apply(YXB x z ev Fits);intros i I;unfold Yj.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros i I;rewrite <- (W i I);unfold Yj.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;pose proof(Ybxe ev rec Gap i I);lia. }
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
+ exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(YqI q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as((Ix & W0) & Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ exact(YfZc x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl Fits). }
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YarP x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem YfCw(e y:state 64 F)stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix /\

Yj7 special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Inv site f args) ->
(forall q,special q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdX stmt e Inv q) ->
Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key & sh & es & tail & -> & Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
pose proof(proj1(proj2(proj1(proj1(proj1 Seed)))))as St.
refine(YdY1 e y key sh es tail ev rec Entry M Fr St entry_transfer _
(YfCx e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YJ stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix & W)Enter Body Fl.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
split;[split|].
- exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es M(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YuX stmt e ev rec M Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YahD stmt e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.

Theorem Ykn1(e y:state 64 F)f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydv YhZ f=true ->YJ site f args ->
YcC(YdN(Yh f0))e Inv site f args) ->
Entry e ->evaluate(YdN(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YfCw e y _ Yx1(fun _=>false)YqI _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End Qcj2.

Module QbTz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbpH QWp Qom QY QT Qkb Qfq Qb8 QhS Qan QZ Qap QbQ Qaj Qxp QaV QyH QQ Qa6 Qgf QjM Qab Qai Qao QJ QkZ QxF Qaa QN QbCZ QG Qam Qaw.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YcQH(x z:S)ev:
YG ev ->Yh3 x ev ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->Yh3 z ev.
Proof.
intros(L & H & _)Fit K.
change(scratchStart<=w2n ev)in L;change scratchEnd with 2965299200 in H.
apply(YXB x z ev Fit);intros i I;unfold Yj;apply K.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YbrK(start x z:S)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yh3 x ev ->Yh3 z ev.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).

intros Fits;apply(YXB x z ev Fits);intros i I;unfold Yj;apply Hz.
all: pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
try(intro Eq;apply(f_equal w2n)in Eq);
rewrite ?Yq in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiND input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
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
YD2 bs tx(set_locals ls(dec_clock x)) ->YG ev ->Yh3 x ev ->Yh3 z ev.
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
intros(_ & H & _)Fits;apply(YXB x z ev Fits);intros i I;unfold Yj.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(YaYD input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End QbTz.

Module QbpS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaAU QaZ6 QUK QaJj Qvg Qom Qas QT QhS Qap QbQ Qxp QaD QaV QhE QsK Qkl QQ QjM Qao QJ QN QG Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Section Writers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma Ybrk(x t:S)ev rec addr site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec addr ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yjt x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->
cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:YvF x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(YVc start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r
Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_ & _ & Data).
apply(Yg54 start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
pose proof LayoutX as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _) & _).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.

Lemma YcdF(x z:S)ev rec a args p ls rt r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
Yab x ev ->Y7 x ->cellP x ev rec a(memory x a) ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YEg(set_locals ls(dec_clock x))ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:Yt7 x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y2i x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_ & Data & _) & _).
apply(Yg54 start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body). }
intros ws Low Top.
exact(Ye7d en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws
M(proj1(proj1(proj1 Cell)))Fr(YMF x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)Arg Body Low Top).
Qed.
End Writers.
End QbpS.

Module Qc2B.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpH QbTy QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QcuU QKJ Q8M QaEJ QPW Qcj2 QbTz QaAU QaZ6 QUK QWK QbpS Qvg Q8y QauI Qas QY QT Qkb QXl QGP Qb8 Qan Qap QbV QbQ Qaj QaD QhE QpV QdN Qkl QQ Qa6 QeV Qgf Qab Qai Qao QJ Qac Qag QkZ QxF Qaa QN QG Qaz Qy8 Qam QKi Qact Qaw Qa7.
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

Lemma Ykor start h pre f0 ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z) /\(Yh3 x ev ->Yh3 z ev)) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre /\Yh3 pre ev.
Proof.
intros Kind Hit H Run Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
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
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec) /\Yh3 pre ev).
{ destruct Result as((((W & _ & R) & Bg) & _) & Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(Ykn1 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here x p ls rt v z Visit((((WaX & Lx0 & Other) & BgX) & Rx) & Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->Yh3 z ev ->
(((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec) /\Yh3 z ev).
{ intros((W & T) & Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YbrK start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z') /\(Yh3 y ev ->Yh3 z' ev)).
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
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
4:{ exact(YcQH x z ev Fr Fit High). }
3:{ exact(YcdF start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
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
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z /\Yh3 z ev).
{ destruct Z as(L & R & Lay & Room);exact(Join L R Lay Room). }
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\Layout y /\Yh3 y ev)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru & Su & Room);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|apply(YXB u y ev Room);intros;unfold Yj;now rewrite(f_equal fst E:memory y=memory u)].
refine(YWA start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su & Room);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YcnF start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_ & _ & _ & _ & Hi);exact(YcQH u y ev Fr Room Hi)]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass & KeepFit).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(conj(Pass(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass & KeepFit).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Lemma Ykn0 input ctxt s0 k sys lower h pre f0 ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec(ev+n2w 112)%w pre /\Yh3 pre ev.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ya7H s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(Ykor start h pre f0 ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
intros St0 Handles Here Visit Enter Run Key.
destruct(YeX2 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap St0 Handles Here Visit Enter Run Key)as(R & L).
refine(conj R(conj L _)).
exact(YiND input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap St0 Handles Here Visit Enter Run Key Fr).
Qed.
End Loss.
End Qc2B.

Module Qdyu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QcH QaVm QaG0 QaVl QbpR Qug QbpA Q5W Qpx QWp QblF Qbgj QbPd QbKo Qbgk QbX7 QbrL QbDg QKJ Q8M QaIP Q8N Qave Qcbn QUK Qvg Q8y QbjT QaRc QbYz QaIQ QaMZ QdA Qas QY QT Qb8 Qan QaK Qa1 Qbg Qcc QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qkv Qai QoB QJ Qac Qag QkZ QTj Qaa QN QG Qaz Qj3 Qaw.
Import Qc2A Qa8A QatA QbZ.
Import QbjW.
Import Qa0a.
Import Qc2B Q4v Qeu.
Open Scope N_scope.

Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma YknF input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
forall d op h t ret ev cont,
reached YU(dec_clock x)Yz d ->Yl d=Yl x ->
(op=244 \/op=250) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl d ->YD x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->
evaluate(Yh(Yaz op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->
Y2P t ev cont /\YZt d t ev /\(~YD t ev ->~YGE t /\Y8D t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old
d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YD x ev)in Ev;unfold YD in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as <-.
change(Y2P t ev rec /\YZt(Yl d)t ev /\(~YD t ev ->~YGE t /\Y8D t));rewrite Frame.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(Yf19 input ctxt s0 k lower(dec_clock x)h t(Yaz op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(Yn _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ Run Flow0).
2:{ intros pre Exec.
exact(proj2(Qc2B.Ykn0(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre(Yaz op)ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec
Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj TxOrder(proj1(proj2 Old)))))). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YaYW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YaYX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YaYx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked))h(Yaz op)pre r _ eq_refl
(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }

Qed.
End Setup.
End Qdyu.

Module Qc2C.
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

Import Qa67 QoW Qqx QbG2 QaSD QavU QbYv QasW Qr2 Q1H QiF QhR QSD Qtj Qcbc Qcbf Qvg QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QaD Qpb QbE Qkl Qa5 QQ QaQ Qa6 Qcy Qab Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaz Qaw.
Import Qcbh Qcbi Qa9J Q8y QEr QaM1 Q0F Qa5J Qazp Qgx Qpx.
Import Qb8 QbQ Qga Qbp.
Import Qcbj Qa8A QatA Qbul QaGf Qa8r Qcc QbS Qt3 Qad QeX QeJ Qfq Qkv.
Import Qdyt Qdyu.
Import QbjW.
Import Qa0a.
Import Q4v.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YjTx lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
G x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Y7 x ->Yln x ->Yq6 x ->
YSr(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybj(Ya2(dec_clock x))pc) ->
reached YU(dec_clock x)Yz en ->Yl en=Yl x ->
List.In(w2n b)[240;241;242;245] ->
YaK x ev rec tail ->Yab x ev ->
reached Yz en(Yh(Yaz(w2n b)))h ->
Yl h=Yl en ->evaluate(Yh(Yaz(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
Y2P z ev rec /\YZt en z ev /\(~YD z ev ->~YGE z /\Y8D z)) ->
YcVM x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YjTr start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(YknF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (YmY bs tx msg fence first x(dec_clock x)eq_refl Read)
en(w2n b)h z r ev rec Site Frame Quiet Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
End Qc2C.

Module Qcj3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Import Qbrt QWp Qap Qxq Qbu.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YevU address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(before_mark YbU(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(YcnP input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target & Addr & Mode).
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
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(Yg5Y address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After(Yei x en ev rec eq_refl St)RM C Idx Order Addr Mode Run
(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qcj3.

Module QcuV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 QWp QarQ QSD Qaw8 QblJ QeD QKJ Qa9H QR9 QUK Qvg Qas Qxq QY QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj QaD Qhk QhE Qkl QQ Qa6 QOR Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Import QbOP Qa5C QhC Qcju QvN Qf3 Qamx QjB QaW Qnl QDP Qi7 Q8u Qcn.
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


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YePe input ctxt s0 k sys h op ev rec a lower kb:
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
(f=strlit "get_account" ->sender_site site=true) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(Ybw1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_ & ((Rz & Cz) & _) & _) & _).
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof LiveX as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:Yqz x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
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

pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:YdQ en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaVI input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+ assert(Held:Yb4 en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YkJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(Yak1 input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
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

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yd9R ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End QcuV.

Module Qdyv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpH QaDU QKJ Qcj2 QaHz QR9 QWK Qxq QY QT Qel QZ Qap QbV Qbu QbQ QTs QFp QQ QjR Qab Q3J Qao Qbv QxF QN Qam Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).

Local Abbreviation Inv:=(fun x=>Entry x /\Yh3 x ev).

Theorem Yj4s(e y:state 64 F)f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcC(before_mark YbU(Yh f0))e Inv site f args) ->
Entry e ->evaluate(before_mark YbU(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YfCw o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ Yakl extra YcA3 _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;unfold Yakl in B;apply andb_true_iff in B as[B Ne].
unfold YRE,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args _[Wr|Ext]Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At((Ix & W) & Fits)En Body Flow.
split;[split|].
{ exact(Yby2 o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
all:(
pose proof(path_mapped _ _ _ _ M At)as Mx;
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev;
destruct En as(vs & _ & Look & _);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->;
destruct state_charge_writes_checked as(A & K & Fw);
pose proof(YF7(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep).
2:{ apply(YXB x z ev Fits);intros i I;unfold Yj;apply Keep;intros j J Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia. }
intros i I;rewrite <-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(Ybxe ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qdyv.

Module Qc2D.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpH QbTy QyJ Qcj3 QaeS QcuV Qaf6 QWp QarQ Qdyv Qbrt QSD QaeR Qalb QaaU QbOP QeD QKJ Q8M QaEJ QPW QcH8 QbTz QaAU QaZ6 QUK QWK QbpS Qvg Q8y Qas Qxq QY QT Qkb QXl QGP Qfq Qb8 Qan QZ Qap QbV Qbu QaE Qgx QbQ Qaj QaD QhE QpV QdN Qkl QyH QQ Qa6 QeV Qgf Qab Qai Qao QJ Qac Qag QxF Qaa QN QbCZ QG Qaz Qy8 Qam Qact Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YiUd input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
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
YD2 bs tx(set_locals ls(dec_clock x)) ->YG ev ->Yh3 x ev ->Yh3 z ev.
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
intros(_ & H & _)Fits;apply(YXB x z ev Fits);intros i I;unfold Yj.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(YaYD input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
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

Lemma Yj4r input ctxt s0 k sys lower h pre op ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Live ev rec(ev+n2w 112)%w pre /\Yh3 pre ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>YevU address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ybw1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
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
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec) /\Yh3 pre ev).
{ destruct Result as((((W & _ & R) & Bg) & _) & Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(Yj4s s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here Sender x p ls rt v z Visit((((WaX & Lx0 & Other) & BgX) & Rx) & Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->Yh3 z ev ->
(((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec) /\Yh3 z ev).
{ intros((W & T) & Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YbrK start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z') /\(Yh3 y ev ->Yh3 z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
destruct(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key)as(R & L).
refine(conj R(conj L _)).
exact(YiUd input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Gap St Ix Here' Path Enter' Body' Key Fr). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(YpK s x z rec Rx W)| |].
2:{ apply(YXB x z ev Fit);intros off Bound.
exact(proj2(proj2(Yj2b off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender))). }
exact(YePe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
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
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
4:{ exact(YcQH x z ev Fr Fit High). }
3:{ exact(YcdF start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z /\Yh3 z ev).
{ destruct Z as(L & R & Lay & Room);exact(Join L R Lay Room). }
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y /\Yh3 y ev)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru & Su & Room);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|apply(YXB u y ev Room);intros;unfold Yj;now rewrite(f_equal fst E:memory y=memory u)].
refine(YWA start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su & Room);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YcnF start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_ & _ & _ & _ & Hi);exact(YcQH u y ev Fr Room Hi)]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass & KeepFit).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(conj(Pass(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass & KeepFit).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc2D.

Module Qb38.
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
Import QVc QcaA QayA Qax5 QakG QbjP QY QT Qkw Qa2 Qb8 QcK QcW QZ QbF Qap Qko Qbg QaE QsY QQ QbZ QiP QgB QyW QoL Qab Qai Qbq QJ Qac Qag QiX Qj4 Qaa QN QG QxG Qj3 Qad Qaw.
Import QbjW QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YdK0 input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yzd s ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Y8D t /\~YD t ev /\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:Ybd s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yi9 ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YdUU s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YxK entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(Ybhn s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YaJL input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive & CurF & Watch & _).
split.
{ refine(YeT6 entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yj;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YD in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as <-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yq in H by lia;lia.
Qed.

Lemma Yb5Q input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yzd s ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
exact(proj2(proj2(YdK0 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run))).
Qed.
End Qb38.

Module Qc2E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhC QS8 QaIN QayA QeD QAs QY QT Qcr Qc5 QaK QaE Qvz QbZ Qbp Qai QdW QC6 Qaf QJ Qaa QN QG Qj3.
Import QbwE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Theorem Ykv0 input ctxt s0 k lower s u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm s ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),u) ->lower<=clock u ->
Yzd s ->~Yee1 s.
Proof.
intros D start U P Site Run Time Rows(en & msg & Context0).
pose proof Context0 as(entry & child & cr & a & final & out & Path & Ret & Local & Frame & Act & Cur & Fr & Lo & Gap & Full & At & Busy & Own & High & Order & Miss & (hp & Heap) & Jr & site & Here & Cm & Args & Cells).
pose proof(Yn _ _ _ _ _ _ Path Local)as Nested.
pose proof(Yn _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
apply Miss.
assert(Ev:YD en child)by(unfold YD;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:Yj en child 112=Word msg)by(unfold Yj;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
destruct Rows as(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(Tables & Ix & Fld & Links) & Log & From & To & A & B).
pose proof(YrL s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ix Fld Links Heap)as Live.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yb2 s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxg s en bs tx anchor fence first hp hp Heap X Y)). }
destruct(Args sender recipient From To)as(Send & Recv).
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(Yajf input ctxt s0 k lower en res fin child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Pro Whole Cut Ev Fr Ptr Live(eq_trans Jr Log)
(eq_trans(Cells 16 ltac:(lia))Send) (eq_trans(Cells 32 ltac:(lia))Recv)
(Lift sender A) (Lift recipient B)p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_ & _ & Keep).
refine(Keep a High _).
intros w y rv Hit Exit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _(YN _ _ C0 _ _ Pro)_ _ Seen)as Cx.
assert(E:body=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(Yn _ _ _ _ _ _ Move Hit)as Read.
exact(Yahv input ctxt s0 k en w y rv a lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Order Exit).
Qed.
End Qc2E.

Module Qc2F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr Qa4m QaEf Q4k QCD QXH QatA Qbcd QbwE QT QU QaK Qap QaE Qgx QbK QaM QQ QbZ QjR Qbp Qab Qai QaH QoB QaaR QJ Qac Qag QkZ QiU Qaa QN QG Qay Qj3 QzG.
Import QbjW.
Import QbjX Qa0a.
Import QxF.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbDs Qa8A QbrL QaIP Qart Qb8 QbS Qad QeJ QbOO Qaj QZ Qaw QhE QqM.

Import QbwN Q8v Qb38 Qc2E QcH5.
Import QayA.
Import Qxq.
Import Qbu.
Import QaM.
Import QbpD.
Lemma Yf17 input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh f)h ->lower<=clock t ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(before_mark YbU(Yh f),h)=(rr,pre) ->YaU rr ->
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall target u en,caller_path YbU target u(Yh f)h ->
reached(Yh f)h Ybm en ->Yx en=Yx u ->
YDt u en ->Yzd en) ->
(forall pre,evaluate(before_mark YbU(Yh f),h)=(None,pre) ->Yh3 pre ev) ->
evaluate(Yh f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
Y2P t ev rec /\YZt s t ev /\(~YD t ev ->~YGE t /\Y8D t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready Rows RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark YbU(Yh f),h)=(rr,pre) ->YaU rr ->
Yx pre=Yx en ->Yaw en ev rec).
{ intros pre en rr Pre L Data.
apply(Yei pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QqM.YdW s ev(ev+n2w 88)%w)as Own.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(Y4g s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark YbU(Yh f),h)=(rr,pre) ->YaU rr ->
Yrj pre t ev ->Y2P t ev rec /\YZt s t ev /\(~YD t ev ->~YGE t /\Y8D t)).
{ intros pre rr Pre L Tail.
destruct(YbHk s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K & E).
split;[exact(YdRd s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybm en ->
evaluate(Ybm,en)=(rr,mid) ->Y7 en).
{ intros en mid rr R Eval.
pose proof(Ya4 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(Yard h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ exact(Reject t _ Early eq_refl(YWC t ev)). }
destruct(classic(Yrj pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yh f)h Ybm en ->Y7 en).
{ intros en Here;destruct(evaluate(Ybm,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(YaVG f h t r ev Kind Mh Flow Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & (target0 & Path0) & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
split.
- refine(YgIe s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I) (Stack pre pre None Run Logic.I eq_refl) (RoomFit pre Run)_ _).
{ unfold YD;rewrite(f_equal globals Back:globals t=globals mid);exact(proj1(proj2(YdK0 input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(Yb5Q input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
- split.
+ refine(Yf18 s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(Yb5Q input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
+ intros _;split;[|exact(YeUd mid t(f_equal(@Yx _)Back) (proj1(YdK0 input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call)))];intro Bad.
pose proof Arena as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
refine(YeUw input ctxt s0 k en mid ev rec[]D Root Act Arena
(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _))
(or_intror(Ykv0 input ctxt s0 k lower en mid D U P Root Call Le Live))Call
(Ybh1 t mid(f_equal(@Yx _)Back)Bad)).
intros a I;inversion I.
Qed.
End Qc2F.

Module Qc2G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwM Qpx Qbrz QWp QarQ QSD QbpC Q4v Qci0 QbDg QblJ QaIP Q8N Qvg Q8y QbjT QaRc QbYz QaMZ QdA Qas Qxq QY QT Qan QaK Qa1 Qbu QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qai QJ Qac Qag QTj Qaa QN QG Qaz Qeu Qaw.
Import QbjW.
Import Qa0a.
Import Qc2D.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qc2F Qa8A QatA QcIW QbZ.
Lemma Yj3Z input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
forall d op h t ret ev cont,
reached YU(dec_clock x)Yz d ->Yl d=Yl x ->
(op=241 \/op=242) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl d ->YD x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->
evaluate(Yh(Yaz op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->
Y2P t ev cont /\YZt d t ev /\(~YD t ev ->~YGE t /\Y8D t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old
d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YD x ev)in Ev;unfold YD in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as <-.
change(Y2P t ev rec /\YZt(Yl d)t ev /\(~YD t ev ->~YGE t /\Y8D t));rewrite Frame.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(Yf17 input ctxt s0 k lower(dec_clock x)h t(Yaz op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(Yn _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ _ Run Flow0).
3:{ intros pre Exec. exact(proj2(Qc2D.Yj4r(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec Before After
Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YaIG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaQK(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YaJX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaI4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YaJY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(Yfhf(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qc2G.

Module Qdyw.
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

Import Qa67 QoW Qqx QbG2 QaSD QavU QbYv QasW Qr2 Q1H QiF QhR QSD Qtj Qcbc Qcbf Q4v Qvg QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QaD Qpb QbE Qkl Qa5 QQ QaQ Qa6 Qcy Qab Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaz Qaw.
Import Qcbh Qcbi Qa9J Q8y QEr QaM1 Q0F Qa5J Qazp Qgx Qpx.
Import Qb8 QbQ Qga Qbp.
Import Qcbj Qa8A QatA Qbul QaGf Qa8r Qcc QbS Qt3 Qad QeX QeJ Qfq Qkv.
Import Qc2C Qc2G.
Import QbjW.
Import Qa0a.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YjTu lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
G x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Y7 x ->Yln x ->Yq6 x ->
YSr(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybj(Ya2(dec_clock x))pc) ->
reached YU(dec_clock x)Yz en ->Yl en=Yl x ->
List.In(w2n b)[240;245] ->
YaK x ev rec tail ->Yab x ev ->
reached Yz en(Yh(Yaz(w2n b)))h ->
Yl h=Yl en ->evaluate(Yh(Yaz(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
Y2P z ev rec /\YZt en z ev /\(~YD z ev ->~YGE z /\Y8D z)) ->
YcVM x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YjTx start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(Yj3Z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (YmY bs tx msg fence first x(dec_clock x)eq_refl Read)
en(w2n b)h z r ev rec Site Frame Value Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
End Qdyw.

Module Qc2H.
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
Import Qma Q0F QhC Qb3I QaVn QcId QbzT Qc07 Qa9L QSX Qa8s QbwW QE0 QeD QKJ Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg QFC QaD QQ Qa6 Qab Qai QBe QJ Qac Qaa QmP QN QkW QdY QG Qaz Qbl.
Import QxF QLy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgBA input ctxt initial k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->mapped h ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
exists a z last ev rec ca sender sp m v,
reached Yz d YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
Yl t=Yl last /\mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
Yaw s ev rec /\Yaw a ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yh3 pre ev) ->Yh3 a ev) /\
record_words s a rec /\YoX s a ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb /\
Yb5B s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x & Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YgyK s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a & ev & rec & ca & sender & sp & fp & m & en & fin & o &
Back & Result & At & Next & Flow & Run & Cm & Kind & Ca & Mark & _ & Off & Size & Scalars & Low & Bound & Room & _ &
Gl & From & Cell & _ & _ & Outside & Fr & Gap & Stack & T & Sender & K & Sp & Fp & Orig & FitA & Saved & Above & Watch & Step).
destruct Result as[(rv & w & Value & Ret)|(ex & Err & Same)];[|congruence].
pose proof(YafB a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YaNj en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)
as(z & last & Loc & Trace & Guard & Rest & Exit).
destruct(YaAu en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)
as[(fault & Fail & _)|(v & depth & Done & _ & _ & Open & Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor(YiR boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Order Before After Me Te K Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
pose proof(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
{ intros key val I H;unfold Ya;rewrite(proj2 Loc)by auto;exact H. }
exists a,z,last,ev,rec,ca,sender,sp,m,v.
refine(conj Start(conj Eval(conj(eq_trans Back Exit)(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _)))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Ca]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
split;[exact Orig|split;[exact Stack|split;[exact FitA|]]].
refine((conj Saved(conj Above(conj(conj Watch Step)_)))).
exact(YewP input ctxt initial k sys d s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
End Qc2H.

Module Qdyx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3I QbpR Qart QaEf QeJ QZ QbS QqM QN Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YklA(s a t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb ->
(forall q,w2n rec<=w2n q ->memory t q=memory a q) ->~YcuG s t ev.
Proof.
intros Nest X Hp Hi(Watch & _)Upper.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Keep:forall q,YdW s ev q ->scratchStart<=w2n q ->memory t q=memory s q).
{ intros q Own Floor.
destruct(Y4g s root stack ev rec tail l hp q Nest X Hp Hi Own Floor)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi q Own Floor)as(_ & Hand & _ & Low & _).
rewrite Upper by exact Low.
exact(proj2(proj2(proj2(Watch q Cls Away Hand Cell)))). }
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) &
(v & d & n0 & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros[Log|[Del|[(u & i & U & I & Lost)|(x & i & V & I & Lost)]]].
- apply Log;apply Keep;[left;exists tab;split;[exact Name|now left]|].
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Del;apply Keep;[left;exists tab;split;[exact Name|right;now left]|].
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Name in U;injection U as <-.
assert(Sm:i<88)by(cbn in I;intuition lia).
apply Lost;apply Keep;[left;exists tab;split;[exact Name|right;right;left]|];
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Slot in V;injection V as <-.
apply Lost;apply Keep;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qdyx.

Module Qc2I.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma Qb3I Qdyx QbpR Qf3 Q1H QbPd QbTm Qbgl QKJ Qa5w Qamx Qvg QaRc Qia Qb8 QcW QZ Qcc QaE QbS QTj Qbh Qjp QnQ.
Import Qcn QcH Qa9L.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yih2(start s a z t:S)ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb:
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yw0 s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaw s ev rec ->
record_words s a rec ->YoX s a ev ->
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb ->
(forall q,w2n rec<=w2n q ->memory t q=memory a q) ->
YD t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
Yiq t cr ev rec(n2w 2)m ->
Yb5B s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(forall ws item,YaA s ws item ->Yba start ws ->w2n pl+64<=w2n ws ->w2n ws+40<=w2n bs ->Yqz z t ws bs) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->Yw0 t msg.
Proof.
intros FullHead Read Clear Layout((A & C & _) & _)
Keep Above Packet Upper Et Ct Link LayoutZ Band World Good
r p(e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge)Loss.
pose proof FullHead as(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain).
pose proof Layout as(ws & item & labels & Work & PL & Placed & Loc & Prefix & Sep & Rows).
unfold YD in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:YaK s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yo4 s t ev rec _ _ Spill(proj1(Ypi _ _ _ _ _ N)))as Trans.
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
assert(AboveAll:YoX s t ev).
{ intros q I;rewrite Upper by lia;exact(Above q I). }
assert(V:spill_chain t child cr((child,cr)::(ev,rec)::tail)).
{ refine(spill_child _ _ _ ev rec(n2w 2)m _ ltac:(discriminate)Link _).
apply Trans;intros q([(i & Small & ->)|Hi] & Away).
- rewrite Upper by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(Keep i ltac:(lia)).
- exact(AboveAll q Hi). }
pose proof(Ylb t child cr _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((l & X) & _).
pose proof X as(_ & (_ & Tf & _) & _).
pose proof(proj1 Prefix)as(hp & Hp & _ & Limit & _).
assert(Stable:~YcuG s t ev).
{ exact(YklA s a t ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb N X Hp Limit Packet Upper). }
destruct(YdC1 start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p
World Layout FullHead Read Good Clear Loss)as[Change|Damage].
- destruct(LayoutZ ws item labels Placed Sep Rows Prefix)as(_ & End).
refine(YdiS s z t ws item pl bs(proj1 Prefix) (proj1 End) (Band ws item(proj1 Prefix)Work PL _)Change).
destruct Change as(w & q & Other & _ & Small & Fit & _).
destruct(live_cache_unique s ws item w q(proj1 Prefix)Other)as(-> & ->);lia.
- destruct Edge as[Eq|Older].
+ injection Eq as <- <-;destruct Damage as[Bad|(No & _)];[exact(Stable Bad)|exact(No A)].
+ destruct Damage as[Diff|(_ & No)].
* destruct(Yatz root stack ev rec tail r p N Older)as(prev & I & _).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap0 & Fr0).
exact(YdIr s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
* apply(No r);exists ev,rec,tail;auto.
Qed.
End Qc2I.

Module Qdyy.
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
Import Qig QIQ Q0F QbTo QzY QSu QbzT QaDC QSv Qc2H Qc2I Qa09 QE0 Q1H QaRb Qax5 QakG Qbgl QeD Qb9 Qamx Qvg QaRc QeH Qas QT Qah Qan QcW QaK QZ QbF Qbg QaE Qaj QaD QQ Qa6 Qab Qai QJ QaW Qac Qag QTj Qaa QN QG Qaz Qad Qbl Qaw.
Import Qa8A Qart QaEf QeJ QbS.
Import QbjW.
Import QbjX Qa0a QY.
Import QxF QLy QbYA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiS1 input ctxt s0 k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->mapped h ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
forall root stack parent cont tail l,
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yh3 pre parent) ->
Y2P t parent cont /\YZt s t parent /\Y8D t.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X Fit.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YgBA input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)
as(a & z & last & ev & rec & ca & sender & sp & m & v & Reach & Eval & Back & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
Orig & ActiveA & RoomA & Saved & Above & Commit & LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YaJL input ctxt s0 k lower entry final child cr m out D U P TimeE
(Yn _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yq in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv & OldCur & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold YD in OldEv,E0;rewrite OldEv in E0;injection E0 as <-.
rewrite OldCur in R0;injection R0 as <-.
destruct Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
destruct(proj1 Prefix)as(hp0 & Hp0 & _ & Hi & _).
assert(FieldsSame:forall i,i<=232 ->Yj t ev i=Yj a ev i).
{ intros i Small;destruct Fr as(_ & R & _);change scratchEnd with 2965299200 in R.
unfold Yj;rewrite AboveChild,High;[reflexivity| |];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split.
2:{ split.
- intro Same;unfold YD in Same,Active;rewrite(f_equal snd Exit:globals t=globals final),Active in Same;injection Same as <-;lia.
- intros _ base frames older Chain.
apply(QbYA.YdMF a t ev rec older base frames Chain ActiveA(RoomA Fit)).
intros i I;apply FieldsSame;cbn[List.In]in I;intuition lia. }
assert(Mid:YZt s a ev).
{ intros q Own FloorQ.
destruct(Y4g s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))). }
destruct(YcFq s a ev rec tail l Fr Sep X
(fun q Cls Hand Away Cell=>proj2(proj1 Commit q Cls Away Hand Cell))Mid)as((v0 & Place & Slot) & _).
exists v0;split;[|rewrite FieldsSame by lia;exact Slot].
intros b c B C0;rewrite FieldsSame in B,C0 by lia;exact(Place b c B C0). }
split.
2:{ exact(YeT6 entry final t child cr sp rec Gap Cap SavedMark(proj1(proj2 Record))Continuation Watch Exit). }
intros q Own FloorQ.
destruct(Y4g s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_ & Hand & _ & Low & _).
rewrite AboveChild by lia;rewrite High by lia.
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))).
Qed.
End Qdyy.

Module QcI8.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QjB QDj Qa05 QaDB Qf3 Q1H QaUz QPW QaEf Qvg Qas QeJ Qp7 QatP QoU QZ Qap QaE QaD QhE QbS Qbp QqM QeX QaR QN Qart Qel QWz.
Import QbzS Qb8.
Import QbjW.
Import QbjX Qa0a QY.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Import Qad Qa8A QaIP QatA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.

Definition YcnH(s0 t0:S) (parent cr:word 64) :=
Y2P t0 parent cr /\YZt s0 t0 parent /\(~YD t0 parent ->~YGE t0 /\Y8D t0).

Lemma Yihg:
~YcnH s t ev rec ->
YcM8 s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E & R & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold YD in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\YD t ev).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }
split.
{ refine(YcFq s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell)))))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
intros No;exfalso;apply No;refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.
End QcI8.

Module Qdyz.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QDj Qa05 QaDB Qf3 QaUz QatP QoU Qap QaE QhE Qbp QqM QaR Qart Qel QWz.
Import QbzS Qb8.
Import QjB QbYj QZi QbOZ QbGU Qa9L Qcjo Qh0 Q1H QFO QWp QPW QaEf Q8u Qvg Qas QeJ Qp7 QaK QZ QaD QQ Qa6 QbS QJ Qac QeX QN QG.
Import QcI8.
Import QbjX Qa0a QY.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Import Qad Qa8A QaIP QatA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.


Lemma Yf2c(z:S):
(forall q,Yel ev rec q ->(forall i,List.In i Yjf ->q<>(ev+n2w i)%w) ->
Yen ev rec q ->cellP s ev rec q(memory s q) ->Ykc s z bs tx msg fence first ev rec q) ->
Yrj z t ev ->YcnH s t ev rec.
Proof.
intros Watch Tail.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\YD t ev).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }
split.
{ refine(YcFq s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell)))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
intros No;exfalso;apply No;refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiSX post last ca o:
Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post(nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->Yrj after t ev) ->
YcnH s t ev rec.
Proof.
intros(en & post' & stop & addr & Witness & Lu & _ & _ & _ & _ & St & Keep & (Pass & _) & _ & _ & _ & Next & Run & Finish)Refund.

refine(Yf2c post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaJ _ _ _ N0)as((Fr & Gap & _) & _).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in *.
+ rewrite <-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
End Qdyz.

Module QdyA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbYj QaJh QLy Q0F Q1H QaE6 Qa9J Q4v QaIP Qvg QVK Q7p Qke QeJ QaK Qa1 QbF QaE QaD QUu QaM QQ QbS Qab QJ Qac QeX QN.
Import QcI8 QbDs Qa4m Qad.
Import QbjX Qa0a QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma YiSZ(s d h t:S)second r hp root stack parent cont tail l:
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached YU s Yz d ->Yl d=Yl s ->
reached Yz d(creation_body second)h ->Yl h=Yl s ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
Yo s hp ->w2n hp<=scratchStart ->~YcnH s t parent cont ->
YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->
Yl t=Yl pre ->
YasR bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev & rec & _ & _ & Stack & _ & _ & _ & Ok & _).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YD in Act,Parent;rewrite Parent in Act;injection Act as <-.
destruct(YbHk s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok(YWC pre parent))as(K & A).
apply Lost;change(YcnH s(Yl t)parent cont);rewrite Back.
split;[exact(YdRd s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok(YWC pre parent))|].
split;[exact K|intro N;exact(False_rect _(N A))]. }
destruct(YO0 h t second r M Result Call)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path & Entry & Site & Out)].
{ destruct Result as[(v & V)|(e & E)].
- subst r.
assert(Cut:prefix_target YiY[] (creation_body second)=Some(YBE second))
by(destruct second;[exact create2_cut|exact Yau3]).
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u & last & Path & _).
destruct(Yz9 _ _ _ _ _ Path)as(z & Z & _).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail0 & root0 & stack0 & _ & _ & hp1 & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e & E0 & Run0 & _)|(v & w & Run0 & _)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YD in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.


End Loss.
End QdyA.

Module QdyB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0F QhC QVd QbeF QcH9 QcIa QbzS Qa9I Q1H QbOQ QaE6 QaRb Q4v Qb9 Qvg Qas Qgg QU QeJ QaK QaD QQ QbS Qab QJ Qac QeX QN Qaq QdY.
Import QcIb QZi Qa6 QG Qb8 QaE Qaa.
Import QcIc Qaz Qaj Qau.
Import QT QcIe Qa9L QbYj QbzT Qai Qan.
Import Qdyy Qdyz QcI8 QdyA Qc05 Qcjn Qa9J Qca Qa1 Qbr Qa4m QaW Qad.
Import QbjW.
Import QbjX Qa0a QY.
Import QxF QLy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Theorem YiSY(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let d:=Ybj(Ya2 s)pc in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n(YE bs)+64<=w2n log ->mapped d ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yek bs tx msg fence first s ->
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached YU s Yz d ->reached Yz d(creation_body second)h ->
Yl h=Yl s ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yh3 pre parent) ->
YcnH s t parent cont.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Flow Fit.
pose proof(Yn _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
destruct(proj1 Prefix)as(heap & Heap & _ & Hi & _).
apply NNPP;intro Lost.
pose proof(Yihg s t parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(YiSZ bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l
Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact I|reflexivity]).
pose proof(YelI s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq
(YmY bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(Yfis s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss & Witness)].
- exfalso.
destruct Hit as(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & EqPre & Origin & Entry & At & Outcome & Setup & Body & InnerFlow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & OldWatch & Warm & prior & ca & Cut & PriorLive & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & Nonce & Reject).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold YD in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold YD in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
apply Lost.
exact(YiSX s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap
Nest X Heap Hi _ last ca o Nonce Reject).
- apply Lost.
destruct Flow as[(v & Ret)|(ex & Err)].
+ destruct(YiS1 input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ v Ret)
root stack parent cont tail l Nest X Fit)as(Place & Frozen & Mark).
split;[exact Place|].
split;[exact Frozen|intros _;split;[|exact Mark];intro Shape].
destruct(YfKd s bs pl rows n bo arr tx log buf address msg fence first lo t input ctxt s0 k d kb h t second r lower
D Site Via U P Time Floor eq_refl Layout Order Before After Mh Miss Shape(or_introl(ex_intro _ v(conj Ret eq_refl))))
as(en & ca & z & last & o & m & G).
repeat match type of G with _ /\ _ => destruct G as(_ & G)end.
destruct G as(ex & Err & _);congruence.
+ destruct(YewM input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ ex Err))
as(ev & rec & Stack & _ & _ & _ & Watch & Step).
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold YD in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
exact(Yf2c s t ev bs tx msg fence first root stack rec tail l heap
Nest X Heap Hi t Watch(YWC t ev)).
Qed.
End Loss.
End QdyB.

Module Qc2J.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QDj Qbih QbpH Qaxv QKJ Qcj2 Qaqy QWK QaAo Qxl QahJ Qel Qap QbQ QxX QQ Qer Qab Qao QJ Qbv QxF Qaa QN Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).

Local Abbreviation Inv:=(fun x=>Entry x /\Yh3 x ev).
Definition YdaI:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].

Lemma YfKv early second:
exists k sh args suffix,creation_cut early second=Seq YdaI(DecCall k sh(strlit "stack_pop")args suffix) /\
Yj7(pair_store second 2)(effect_function(YadJ second)5)suffix=true.
Proof. destruct early,second;do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. Qed.

Lemma Yiiz(h y:state 64 F)early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false /\f=strlit "get_account") ->YJ site f args ->
YcC(creation_cut early second)h Inv site f args) ->
Y1H(creation_cut early second)h Inv ->
Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yj7(pair_store second n)(effect_function(YadJ second)5)q=true ->
YdX(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YfCx o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move h(creation_cut early second) (YadJ second)
(fun f=>negb second &&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[
intros f B;unfold YadJ in B;rewrite !orb_true_iff in B;
destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold Yacu in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity
|apply bool_decide_spec in Ex;subst f;left;reflexivity
|now right;right]].
all:try solve[
intros site f args B W Here x p ls rt v z Visit;
refine(Writers site f args _ Here x p ls rt v z Visit);
unfold YadJ in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;
apply orb_true_iff in B as[R|R];
[unfold Yacu in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W
|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(YbLL _ _ _ Sp Off)as(fuel & k & size & f & args & tail & Bad & _);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(YbLL _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
injection E as <-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YfKv early second)as(key & sh & es & tail & Shape & Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YdaI,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ydf _(YbP 8)YdaI ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D & _ & Bt & _).
pose proof(entry_transfer o bs tx msg fence first ev rec a P Move)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj2(proj1(proj1(proj1 Ie)))))as St.
refine(YdY1 e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(Yn _ _ _ _ _ _ Visit At)). }
assert(Here:YJ stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix & W)Enter Body Fl.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
split;[split|].
- exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es Me(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YuX stmt e ev rec Me Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YahD stmt e ev rec(rec+n2w i)%w _ Me Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.

End Prefix.
End Qc2J.

Module Qcbo.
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
Import QDj QaNt Qbru QPl QvN Qaf6 QWp QSD Qbdw Qaxv QKJ QUK Qvg Qas Qqa Qan Qap QbQ QaD QQ QN Qaw Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YF<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma Yeve x z hp top:
fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out(ws & item & labels & Work & PW & Placed & Loc & Cache & Gap0 & Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb
Out Floor(proj1 Work)Before After Rows Cache)as(NewRows & NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & q & _ & _ & _ & (H & _ & _ & BT & TF & FM & MF & FH & _) & _).
pose proof(Yc7 x hp q(fresh_old _ _ _ _ Out)H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.

Theorem Yijg h early second:
mapped h ->YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
Y1H(creation_cut early second)h(fun x=>
((Ykc s x bs tx msg fence first ev rec watch /\
Has x /\Yux s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
YjB bs pl rows n bo arr tx log buf msg fence first x /\Yk1 s x ev msg) /\
Yab x ev /\Y7 x) /\record_words s x rec).
Proof.
intros M Steps;apply(Yasn _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W & Lx & Rest) & Bg) & Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yaa hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YaNn early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(Yc7 x hp q H Q)as ->;exact Bound. }
destruct(YbZw s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
exact(conj(conj(conj Wz(conj(Yeve _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End Qcbo.

Module QdyC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QLy Qcbo Qbru QPl QJ3 Qaf6 QWp QarQ QSD Qbdw Qaxv Qbgm Qaw8 QeD QKJ Qa9H QcH8 QbTz QaAU QUK Qvg Qas QY QT QU Qkb Qqa Qan QZ Qap QbQ Qaj QaD Qhk QUu QQ Qa6 QOR Qab Qai Qao QJ Qac QxF Qaa QN QG Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Offset.
Context(off:N)(Small:off<=232).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yifn input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec a z /\record_words x z rec /\Yj z ev off=Yj x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YaQI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YiY _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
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
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Yewl off Small input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Offset.
Section Prefix.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YF<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem Yiiw h early second:
mapped h ->YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
Y1H(creation_cut early second)h(fun x=>
(((Ykc s x bs tx msg fence first ev rec watch /\
Has x /\Yux s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
YjB bs pl rows n bo arr tx log buf msg fence first x /\Yk1 s x ev msg) /\
Yab x ev /\Y7 x) /\record_words s x rec) /\Yh3 x ev).
Proof.
intros M Steps;apply(Yasn _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit((((W & Lx & Rest) & Bg) & Rx) & Fit)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yaa hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YaNn early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(Yc7 x hp q H Q)as ->;exact Bound. }
destruct(YbZw s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
split;[|exact(YcQH x z ev Fr Fit(fresh_high _ _ _ _ Out))].
exact(conj(conj(conj Wz(conj(Yeve bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End QdyC.

Module QdyD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qca2 Qbrv QLy Qc2J QdyC QbKc QbpH Qbru Qf3 QvN Qaf6 QWp QSD Qaxv Qbgm QeD QKJ Q8M QaEJ QPW QbTz QaAU QaZ6 QUK QWK QbpS Qvg Q8y QDP Qas QY QT Qah Qkb Qau Qel Qb8 Qan QaK Qap QbQ Qaj QaD QhE QawO QbY QUu QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag QxF Qaa Qjr QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yiiy input ctxt s0 k sys d lower h pre early second ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Yh3 pre ev.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Out:YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YbBV s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ybdd Ybdc).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(Yam _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yam _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold YbY;rewrite A,B;exact Scratch.
}
pose proof(Yiiw s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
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

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
refine(proj2(Yiiz s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h pre early second Mh _ Pair _ Run)).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit((((WaX & Lx0 & Other) & BgX) & Rx) & Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->Yh3 z ev ->
(((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec) /\Yh3 z ev).
{ intros((W & T) & Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\YJ q f args).
{ destruct early;[exact(YgN YKv _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YbBH s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YbNc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(YpK s x z rec Rx W)| |].
2:{ apply(YXB x z ev Fit);intros off Bound.
exact(proj2(proj2(Yifn off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body))). }
destruct Lx0 as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgN YiY _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YbrK start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End QdyD.

Module Qc2K.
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

Import Qa67 QoW Qqx QbG2 QaSD QavU QbYv QasW Qr2 Q1H QiF QhR QSD Qtj Qcbc Qcbf Q4v Qvg QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QaD Qpb QbE Qkl Qa5 QQ QaQ Qa6 Qcy Qab Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaz Qaw.
Import Qcbh Qcbi Qa9J Q8y QEr QaM1 Q0F Qa5J Qazp Qgx Qpx.
Import Qb8 QbQ Qga Qbp.
Import Qcbj Qa8A QatA Qbul QaGf Qa8r Qcc QbS Qt3 Qad QeX QeJ Qfq Qkv.
Import Qc2C Qc2G.
Import Qdyw QdyB Qjp Qbh.
Import QdyD QLy QaeS Qaxv QPW QDj QLW Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Ygu5 lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
G x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Y7 x ->Yln x ->Yq6 x ->
YSr(dec_clock x)y ->
YcVM x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch.
refine(YjTu start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
destruct Pc as(pc & ->).
assert(Cre:exists second,Yaz(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Kind as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second & Op).
rewrite Op in Hit,Body.
pose proof(YmY bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(YiR _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ycxr bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l & X) & _).
pose proof Bank as(e & q & rest & root & stack & Live & Nest & Spill & _).
destruct C as(E & R & Chain).
pose proof(proj1 Live)as(Act & Cur & _).
unfold YD in Act;rewrite E in Act;injection Act as <-.
rewrite R in Cur;injection Cur as <-.
pose proof(Ylb x ev rec _ Spill _ Chain)as Same;injection Same as <-.
pose proof(Yhz x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
refine(YiSY bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
(dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower
D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow _).
intros pre Exec.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(YjR(dec_clock x)ev rec 112 Fr Gap(proj1 Xt)eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(change(YD x child)in E';unfold YD in E';rewrite E in E';now injection E').
subst child.
exact(Yiiy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys _ lower h pre false second ev rec kb(ev+n2w 112)%w
D Sys(Yn _ _ _ _ _ _ Iter Site)Hit U P Time ltac:(lia)Order H Exec Before After
Buffer Arena Fr Gap(proj1 Xt)Cls Hand Cell TickLayout(ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj(proj2(proj1(proj2 Gx))) (proj1(proj2 TickRead)))) (proj1 TickRead ev E)).
Qed.
End Cleanup.
End Qc2K.

Module Qb39.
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
Import QN Qap Qcj Qpb QbQ Qcf.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaG Qazm QgW QY QA6 QlT QbA QbW Qad QaA Qar Qaaf.
Import QnJ QbTv Qpa Qcj QZ Qb8 QaE QdN.

Lemma head_reads {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Ys1 bs pl rows n bo arr tx log builder msg fence first s ->YI3 s bs tx msg.
Proof.
intros(((_ & Cache & Idx) & _) & (child & rec & a & b & _ & _ & _ & _ & (hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L)).
destruct(YSu s hp bound child msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yo in H,P;rewrite H in P;injection P as <-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.


Lemma YexG {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:
Ys1 bs pl rows n bo arr tx log builder msg fence first s ->YD s ev ->
exists a b,YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(_ & child & rec & a & b & _ & _ & _ & (E & _) & L)Act.
unfold YD in *;rewrite Act in E;injection E as <-;now exists a,b.
Qed.

Lemma Yf4C {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec:
Ys1 bs pl rows n bo arr tx log builder msg fence first s ->YD s ev ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yaw t ev rec ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory t q=memory s q) ->
Ybx t msg ->Yqj s t bs tx msg ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros R E Tables St Fr Low Gap High Order Re.
destruct(Re(head_reads s bs pl rows n bo arr tx log builder msg fence first R))as(Reads & Keep).
refine(YcxP t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap(proj1 St)_).
destruct(YexG s bs pl rows n bo arr tx log builder msg fence first ev R E)as(a & b & _ & _ & A & B).
assert(H:forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i).
{ intros i I;apply High;destruct Fr as(L & Top & _);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybf;unfold Y8 in *;unfold Yj in H,Keep;split;rewrite H,Keep by auto;assumption.
Qed.
End Qb39.

Module QbDt.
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
Import Qb39 QnJ Qas QY Qap QaE QtP QdN Ql3 Qnq Qgf Qcf Qac QN QdO Qbo.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(Ys1(F:=F)bs pl rows n bo arr tx log builder msg fence first).

 
Definition Ya8H(s:S)ev:Prop:=
Yee s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b.

Lemma YkNj(s:S)ev:RH s ->YD s ev ->Ya8H s ev.
Proof.
intros R A;exact(conj(proj1 R)(YexG s bs pl rows n bo arr tx log builder msg fence first ev R A)).
Qed.

Lemma YgVB(s:S)ev rec:
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
Ya8H s ev ->RH s.
Proof.
intros Fr L Gap St(Ix & a & b & Link).
split;[exact Ix|exists ev,rec,a,b;exact(conj Fr(conj L(conj Gap(conj St Link))))].
Qed.

Lemma Ye1j(s t:S)ev:
Ya8H s ev ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory s q) ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->Ya8H t ev.
Proof.
intros(Ix & a & b & L)K D B W H.
split;[exact(YQG s t _ _ _ _ _ _ _ _ _ _ _ _ Ix K D B W)|].
exists a,b;exact(Yx2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L K D B W H).
Qed.

Lemma Ye1i(s t:S)ev:Yl t=Yl s ->Ya8H s ev ->Ya8H t ev.
Proof.
intros E R;refine(Ye1j s t ev R _(f_equal memaddrs E)(f_equal be E)_ _).
- intros;now rewrite(f_equal globals E:globals t=globals s).
- intros;now rewrite(f_equal memory E:memory t=memory s).
- intros;unfold Yj;now rewrite(f_equal memory E:memory t=memory s).
Qed.

Lemma YkNk(s t:S)ev hp top:
Ya8H s ev ->table_heap_frame s t hp top ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->Ya8H t ev.
Proof.
intros(Ix & a & b & Tables & (floor & Rows) & Links) [H P Al Span BG TG D B W]Slots.
pose proof(YbgZ s t bs pl rows n bo arr tx log builder msg fence first hp top Ix H P Al Span BG TG D B
(fun q _=>W q))as New.
destruct(Ya5s s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp Tables H Rows Links D B
(fun q _=>W q)Slots)as(R & L).
split;[exact New|exists a,b;exact(conj(proj1(proj1 New))(conj(ex_intro _ hp R)L))].
Qed.
End ReturnReads.
End QbDt.

Module QdyE.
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

Import QnJ QbDt QbM QY Qh8 Qah QeO QfF QZ QbF QaE QQ QcO Qni QN QhH Qav Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhXj(s t:S)p bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yce t ->evaluate(Ywz,s)=(None,t) ->
YD s p ->Ya8H bs pl rows n bo arr tx log builder msg fence first s p ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Ms Stack Run P RR.
pose proof Stack as St.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct St as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(YsT en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
change(YD s ev)in A;unfold YD in A,P;rewrite P in A;injection A as <-.
destruct Stack as(v & b0 & _ & _ & _ & Av & Cr & More).
unfold YD in Av;rewrite Ev in Av;injection Av as <-.
rewrite Cur in Cr;injection Cr as <-.
destruct(Ynl en u p rec err rv[]eq_refl Ms E P C Fr Gap eq_refl Body)as(_ & High).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).

refine(YgVB _ _ _ _ _ _ _ _ _ _ _ _ _ p rec Fr Lo Gap(conj Ev(conj Cur More))_).
refine(Ye1j _ _ _ _ _ _ _ _ _ _ _ _ s(set_locals(locals s)u)p RR _ D Byte(fun a B=>Words a ltac:(lia))_).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];cbn;tauto.
- intros j J;unfold Yj;apply High;split.
+ intros i I Eq;apply Ydg in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdyE.

Module QdyF.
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

Import QbpP QbaZ Qr2 Qtj QnJ Qpa QdyE QbDt QTz QdA Qas Qh8 Qfq Qcz QiR Qoc Qdi Qa1 Qbj QaE QaD Qa5 QQ QbS QcO QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Yh25(x y:S)j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YbL start y ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
Ya8H bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z p) ->Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
assert(St:Yce y).
{ destruct Next as(c & d & rest & rt & st & V & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exists c,d;exact(conj Fr(conj(Ycz y c d V)(conj Gap(proj1 V)))). }

pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Rz.
destruct Suffix as[EndZ|(h & u & H & Catch & U)].
- destruct St as(v & b & Fr & Lo & Gap & Stack).
pose proof(proj1 Stack)as Act;unfold YD in Act.
rewrite(f_equal globals EndZ:globals y=globals z),(proj1 Exit)in Act;injection Act as <-.
exact(YgVB _ _ _ _ _ _ _ _ _ _ _ _ y p b Fr Lo Gap Stack
(Ye1i _ _ _ _ _ _ _ _ _ _ _ _ z y p EndZ Rz)).
- assert(Su:Yce u)by(change(Yce(Yl u));now rewrite <-U).
refine(Y1Q _ _ _ _ _ _ _ _ _ _ _ _ u y U _).
refine(YhXj h u p _ _ _ _ _ _ _ _ _ _ _ _ _ Su Catch _
(Ye1i _ _ _ _ _ _ _ _ _ _ _ _ z h p H Rz)).
+ change(mapped(Yl h));rewrite H;exact(YP _ _ _ _ Call Me).
+ unfold YD;rewrite(f_equal globals H:globals h=globals z);exact(proj1 Exit). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QdyF.

Module Qbw7.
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
Import QnJ QbDt Qas QY Qac QN QdO Qbo.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(Ys1(F:=F)bs pl rows n bo arr tx log builder msg fence first).

Definition Ya8J(i:N):=(i=168 \/i=176) \/ (i=24 \/i=40).
Definition Y6Q(base s:S)ev:Prop:=
Ya8H bs pl rows n bo arr tx log builder msg fence first s ev /\
forall i,i=24 \/i=40 ->Yj s ev i=Yj base ev i.

Lemma YdcW base(s t:S)ev:Yl t=Yl s ->Y6Q base s ev ->Y6Q base t ev.
Proof.
intros E(R & Buf);split;[exact(Ye1i _ _ _ _ _ _ _ _ _ _ _ _ s t ev E R)|].
intros i I;exact(eq_trans(f_equal(fun x:S=>Yj x ev i)E)(Buf i I)).
Qed.
Lemma YdcX base(s t:S)ev:
Y6Q base s ev ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory s q) ->
(forall i,Ya8J i ->Yj t ev i=Yj s ev i) ->Y6Q base t ev.

Proof.
intros(R & Buf)K D B W H;split.
- exact(Ye1j _ _ _ _ _ _ _ _ _ _ _ _ s t ev R K D B W(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
Lemma Ylz6 base(s t:S)ev hp top:
Y6Q base s ev ->table_heap_frame s t hp top ->
(forall i,Ya8J i ->Yj t ev i=Yj s ev i) ->Y6Q base t ev.

Proof.
intros(R & Buf)Fm H;split.
- exact(YkNk _ _ _ _ _ _ _ _ _ _ _ _ s t ev hp top R Fm(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
End ReturnReads.
End Qbw7.

Module Qc2L.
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
Import Qd6 Qgb QY QT Qyl QT7 QBk QuS Qap QahF QjE QoK QaE Qm4 QaV Qa0 QQ QUq QYE QwA Q8F QdX Qqk QR5 QwM Qcf QJ Qamb Qjt QN QRe Qae.
Import Qbw7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Ydye(ev a:word 64):=exists j,Ya8J j /\ a=(ev+n2w j)%w.

Lemma Yf5n ev a:YG ev ->Ydye ev a ->
w2n ev<=w2n a /\(forall i,i<=232 ->~Ya8J i ->a<>(ev+n2w i)%w).
Proof.
intros Fr(j & J & ->);unfold Ya8J in *;split.
- rewrite frame_offset by(first[exact Fr|lia]);lia.
- intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite !frame_offset in Eq by(first[exact Fr|lia]);lia.
Qed.
Lemma YgIE {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall a,Ydye ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
intros a Watch;destruct(Yf5n ev a Fr Watch)as(Above & Off).
assert(Free:YaTn ev a)by(intros i I;apply Off;unfold Ya8J;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YfQh {F}(s t:state 64 F)args ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,Ydye ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(YgIE en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(YgIE en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YkMS {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
forall a,Ydye ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros a Watch;destruct(Yf5n ev a Fr Watch)as(Above & Off).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;unfold Ya8J;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.
End Qc2L.

Module QdyG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2L QbDt Qas QY Qyl Qa2 QT7 Q6d QBk QuS Qap QahF Qm4 Qbr QQ QUq QwA QgR Qqk QR5 Qamb QN QBl QRe Qae.
Import Qbw7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import SourceSemantics.

Import Qbw7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbw7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section ReturnResultReads.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(Y6Q(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma Ykxp(s t:state 64 F)ev rec:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
RR s ev ->RR t ev.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).

refine(Ylz6 _ _ _ _ _ _ _ _ _ _ _ _ base0 s t ev hp top Ls _ _).
2:{ intros i I;apply(YkMS s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero Run);exists i;auto. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Ypy;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.

Theorem YgNY(s t:state 64 F)p ev rec r:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->RR s ev ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->RR t ev.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
pose proof(Ykxp s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

refine(YdcX _ _ _ _ _ _ _ _ _ _ _ _ base0 u t ev GU _ D B Low _).
- intros k I;refine(YbD k _(Ybw k 8)(Yyo p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros i I;destruct Q as[->| ->];eapply(YfQh u t _ ev rec r Mu Fr(proj1 Iu)Push Flow);exists i;auto.
Qed.
End ReturnResultReads.
End QdyG.

Module QcI9.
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
Import QaKh Q1H Qtj QaXU Qpa Qbnx QbDt QdyG Q9E QCq QbM Qas QY Qa2 Qanj Qaor QU Qxo Qyr Q82 QbSL QBk QuS QcW QZ Qf7 Qcc QaE QbQ Qm4 QaD QQd QQ QKc QOg QwA Qqk Q1j QP2 QbSM QqM Qams Qjz QaH QTV Qac Qni QbA Q3t QeX QN QdO Qay Qet QV2 Qbl Qae.
Import Qpb Qcj Qap Q8i Qm5 QjA.
Import Qbw7 Q8r.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YfW9(s u v:S)child parent previous o:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->YkO u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Y6Q bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_ & Ja & Ia & _ & High & _).

refine(YgNY _ _ _ _ _ _ _ _ _ _ _ _ s c v Yy8 parent previous o(or_introl eq_refl)Mc Fr Ic FC _ Tail Flow).
pose proof(YP _ _ _ _ Roll Mu)as Ma.
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
pose proof(YkNj _ _ _ _ _ _ _ _ _ _ _ _ a parent(conj(proj1 Ja)(proj1(proj2 Ja))) (proj1(proj1 Ia)))as Ra.
pose proof(YKC a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Ra0:Y6Q bs pl rows n bo arr tx log builder msg fence first s a parent).
{ split;[exact Ra|intros j J;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
refine(YdcX _ _ _ _ _ _ _ _ _ _ _ _ s a c parent Ra0 _ D B _ _).
+ intros key I;refine(YbD key _(Ybw key 8)Ynh _ a c _(proj1 Ma)Account).
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros q H;apply Keep;intros i I Eq;subst q;cbn in I;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros j J;unfold Ya8J in J;apply Keep;intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yheg(s u c:S)child parent previous:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->
YG parent ->Ybf s parent msg ->mapped u ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yc0,u)=(None,c) ->
Yd0 c parent previous bs pl rows n bo arr tx log builder msg fence first ->
Y6Q bs pl rows n bo arr tx log builder msg fence first s c parent.
Proof.
intros builder Joint Fr Parent Mu Above Ch Iu View Cu Pu Logs Fu Succ Ic.
destruct(Ylsc s u parent previous bs pl rows n bo arr tx log builder msg fence first Joint Fr Parent Iu View)as(a & b & LinkU).
assert(Site:Qams.Ycup u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(Yb7f u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
split.
2:{ destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & L).
destruct(Yc0x u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top & _ & _ & _ & Fields & _).
intros i I;rewrite Fields by(unfold Yzi;cbn;intuition congruence).
injection View as Mem Dom Be;unfold Yj;now rewrite Mem. }
split;[exact(proj2 Ic)|exists a,b].
assert(Extra:Yuh u(Yb5V parent)).
{ destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _).
pose proof Pu as(tab & kk & nn & oo & cc & sz & st & Htab & Ready & Order0 & OwnLog & Bound & Later & Clear).
pose proof Order0 as(_ & O0 & N0 & K0 & Tb).
pose proof(Yb5S u parent previous(Yev u parent previous Pu))as Own0.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
assert(D0:Qanj.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yc0w u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 Iu))Ptr Limit).
destruct(Yb5t u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(Yas1 u parent child Mu(proj1(proj1 Iu))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo addr A.
exact(Yc10 u bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]parent previous hp old fresh warm Cu(or_introl eq_refl)L tab Htab keys nodes ord cap size stride R ns Ns Lo addr A). }

intros en dst src At D S;right;right;right.
destruct(Yajn u en parent dst(proj1 Mu)(proj1(proj1 Iu))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite <-Etab;unfold Y8;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(YddO u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(top2 & Ptr' & Lo & Hi).
assert(Re:Ymt en tab kk nn oo cc sz st).
{ refine(YSZ u en tab kk nn oo cc sz st Ready(YbN _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists top2;split;[exact Ptr'|lia].
- intros addr A;rewrite Mem2;exact(Keep addr A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros addr A;pose proof(YePX parent addr Fr A).
split;[change(w2n Yy)with scratchStart;lia|unfold YEm,Ysv;lia]. }
exact(YjZZ u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ a b Mu Fr Above Ch Iu LinkU Site Extra Succ).
Qed.

Theorem YhvW(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Y6Q bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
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
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YfW9 s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

refine(YgNY _ _ _ _ _ _ _ _ _ _ _ _ s c v YtA parent previous o(or_intror eq_refl)Mc Fr Ic FC _ Tail Flow).
exact(Yheg s u c child parent previous Joint Fr Parent Mu Above Ch Iu View Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Ic).
Qed.
End Return.
End QcI9.

Module QbYB.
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

Import QY QoZ QU QTm Qow QJ8 Qqk QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YbES root(start s t:S)child empty o:
reached root start YdO s ->
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(YiG,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
let x:=set_var(strlit "empty")(ValWord empty)s in
exists p v,Ya x(strlit "child")child /\
((Yj s child 160<>panSem.Word(n2w 0) /\p=Yji) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yyw)) /\
reached root start p x /\evaluate(p,x)=(o,v) /\Yl t=Yl v.
Proof.
intros At Kind Child Empty Body GoodFlow x.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as D.
assert(G:eval s YRH=Some(ValWord(n2w 1)))by(unfold YRH;cbn[eval];rewrite Kind;reflexivity).
assert(Enter:reached root start Yafy s)by(exact(reached_child _ _ _ _ _ _ D(branch_run _ _ _ s _ G))).
let other:=eval cbv delta[YiG YdO]iota beta zeta in(match YiG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YRH Yafy other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(Yafy,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))YaUh s(ValWord empty)Empty eq_refl))as ChoiceAt.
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
rewrite(proj2 create_choice_shape)in ChoiceAt.
destruct(classic(err=n2w 0))as[->|NZ].
- assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice.
exists Yyw,v;refine(conj Cx(conj(or_intror(conj Cell eq_refl))(conj _(conj Choice eq_refl)))).
exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
- assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite T in Choice.
exists Yji,v;refine(conj Cx(conj(or_introl(conj _ eq_refl))(conj _(conj Choice eq_refl)))).
+ intro Z;assert(Z0:Yj s child 160=panSem.Word err)by exact Cell;congruence.
+ exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
Qed.
End QbYB.

Module Qc2M.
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
Import QbYB QbDt Qas QY Qyl Qah Qa2 QU QTm Qce Qcz Qow QuS QZ Qap QbV Qbw QaE QJ8 QQ Qqk QJ Qac QN QdO QcE.
Import Qbw7.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(Y6Q(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example release_keys:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)Ylu=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_dispatch_reads(en s last:S)result parent prev child empty:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcz.finish_body en YdO s ->
YG parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=Yji) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yyw)) ->
reached Qcz.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
RR v parent) ->
RR last parent.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(YiG,s)=(r,t) /\
((r=None /\evaluate(YiF,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YiG YiF,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)t last exn(proj1(YP _ _ _ _ Pref M))Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(YbES Qcz.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).

pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as O.
pose proof(YdcW _ _ _ _ _ _ _ _ _ _ _ _ base0 v t parent Frame O)as R.
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|exact R].
pose proof Fr as(Pf & Roof & _).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YP _ _ _ _ Run M)as Mt.

assert(Keep:forall q,w2n q<>w2n parent ->memory last q=memory t q).
{ intros q Off.
refine(YgH YiF t q(proj1 Mt)_(YiF,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Y8O as(Calls & Glob & Checked).
apply(YAI _ _ _ _ _ _(proj1 Mt)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Checked).
intros i[<-|[]]Eq.

rewrite Eq,(proj1 WORD_ADD_0)in Off;lia. }
destruct(evaluate_invariants _ _ _ _ Release)as(D & _ & B & _).
refine(YdcX _ _ _ _ _ _ _ _ _ _ _ _ base0 t last parent R _ D B _ _).
- intros k I;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_keys _ I)t last _(proj1 Mt)Release).
- intros;apply Keep;lia.
- intros i I;unfold Ya8J in I;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Reads.
End Qc2M.

Module QdyH.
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
Import Qa4p QbO7 Qada Qafz Q6g Qpa QcI9 Qc2M QbDt Q8i QadU QTz Qas QY QZ QaE QbQ Qm4 Qpb QQ QKc QOg Qcf Qac QaR QN Qet.
Import Qbw7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiIJ(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->YkO s parent prev ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YcsI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
Y6Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros M Bank(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _ & Pk & _)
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

refine(YdcW _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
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

enough(Lost:Y6Q bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
exact(YfW9 bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok).
Qed.
End QdyH.

Module Qcj4.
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
Import Qtj QaXU Qcub Q9E QbM Qas QY QU QcW Qf7 QaE QbQ Qm4 QQ QKc QOg QwA Qqk QTV Qac Qni QbA QeX QN QQ9 QdO Qet.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YcQq {F}(head s u v:state 64 F)child rec parent previous kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(None,v) ->
Ywl v scratchStart(w2n previous).
Proof.
intros builder G M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Off Size Which Arm.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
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
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.

exact(YdUK head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf).
Qed.
End Qcj4.

Module QdyI.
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

Import QbDt Qas QY Qa2 QuS QZ Qap QbV Qbw QaE QQ QJ QN QQ9 QdO QbU.
Import Qbw7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ReturnCopy.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(Y6Q(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)Ylu=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)Ylu=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yiao(x s t:state 64 F) (ev rec:word 64)r:
mapped x ->YG ev ->YD s ev ->
w2n rec+104<=w2n ev ->Ywl x scratchStart(w2n rec) ->
evaluate(YrJ,x)=(None,s) ->evaluate(YiF,s)=(r,t) ->RR x ev ->RR t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YP _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yao7 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

refine(YdcX _ _ _ _ _ _ _ _ _ _ _ _ base0 x t ev Gi _(eq_trans Dom Dx) (eq_trans Be Bx)_ _).
- intros k I;rewrite Keys by exact I.
exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.

- intros i I;unfold Ya8J in I;unfold Yj;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
End ReturnCopy.
End QdyI.

Module QdyJ.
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
Import QdyI QbDt Qas Qyl Qah QU Qce Qcz Qow QuS Qm5 Qap QaE QJ8 QQ QwA Qqk QJ QN QyE QQ9 QcE.
Import Qbw7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(Y6Q(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma YjGv(en s last:S)result parent prev kind:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcz.finish_body en YdO s ->
YG parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->
(forall p v,(p=Yji \/p=YkE) ->
evaluate(p,s)=(None,v) ->Ywl v scratchStart(w2n prev)) ->
(forall p v o,(p=Yji \/p=YkE) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
RR v parent) ->
RR last parent.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(YiG,s)=(r,t) /\
((r=None /\evaluate(YiF,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YiG YiF,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)t last exn(proj1(YP _ _ _ _ Pref M))Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=Yji \/p=YkE) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yji;now split;[left|].
- exists YkE;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p & Which & Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }

exact(Yiao _ _ _ _ _ _ _ _ _ _ _ _ base0 u t last parent prev _(YP _ _ _ _ Pick M)
Fr Ev Gap(Range p u Which Arm)Run Release(Account p u None Which Arm(or_introl eq_refl))).
Qed.
End Reads.
End QdyJ.

Module QdyK.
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
Import QaKh Qcj4 Qtj QaXU Qpa QcI9 QdyJ QbDt QTz Qas Qcz QaD QQ QalU QN.
Import Qbw7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem YjGD(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yq9 x en child rec parent prev kind message rest ->YjD x en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped en ->G en ->Y7i bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
Y6Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z parent.
Proof.
intros G Bx(Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).

refine(YdcW _ _ _ _ _ _ _ _ _ _ _ _ en last z parent(eq_sym End)_).
refine(YjGv _ _ _ _ _ _ _ _ _ _ _ _ en en u last result parent prev kind Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YcQq head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhvW bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
Qed.
End Return.
End QdyK.

Module QdyL.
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
Import Qam0 Qc2L QbDt Qas QY QZ Qap QaE Qm4 Qbr QQ Qcf QN QBl Qai0.
Import Qbw7.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yiir(base0 s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Y6Q bs pl rows n bo arr tx log builder msg fence first base0 s ev ->
Y6Q bs pl rows n bo arr tx log builder msg fence first base0 t ev.
Proof.
intros builder M Fr Ix Run Flow R.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }

assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }

refine(YdcW _ _ _ _ _ _ _ _ _ _ _ _ base0 z t ev End _).
refine(YdcX _ _ _ _ _ _ _ _ _ _ _ _ base0 s z ev R _(eq_trans D Dx) (eq_trans B Bx)W _).
- intros k I;rewrite <-G;apply Keys;apply List.in_or_app;right;apply List.in_or_app;now left.
- intros i I;unfold Yj;rewrite(YfQh x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Push Flow _(ex_intro _ i(conj I eq_refl))).
unfold Ya8J in I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia.
Qed.
End QdyL.

Module QdyM.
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
Import Qpf QbOT Qa4p Qb39 Qr2 QcjR Qtj Qada Qafz QeD Q6g QGm QcI9 QdyL Qc2M QbDt QabQ Q8i QadU QTz QabO Q9E QbM Qas Qcj QY QT Qyl QBk Qcz Qm5 Qan QZ QaE Qm4 QaD QQ QKc QOg Qa6 Qai QJ Qac QaS Qni QbA QaR QN QdO QG Qai0 QdZ.
Import Qbw7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjOT input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
Y6Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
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

refine(YdcW _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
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

assert(Pm:Ybf mid parent msg).
{ pose proof(proj2(Replay(head_reads s bs pl rows n bo arr tx log builder msg fence first(conj(proj1 Joint)(proj1(proj2 Joint))))))as Keep.
unfold Ybf,Y8 in Parent |- *;unfold Yj in Keep,Slot;rewrite !Slot,!Keep by(auto;lia);exact Parent. }
pose proof(Y4Y x child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]
Cx(or_introl eq_refl)Px Mx Fr Above Name Ix Own Fl)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mx)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head x c child parent prev bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Above Name Ix Pl Bo Gx Sites Succ)as(_ & Ic & Fields).
enough(Lost:Y6Q bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
refine(Yiir mid c y parent prev o bs pl rows n bo arr tx log buf msg fence first(YP _ _ _ _ Succ Mx)Fr Ic Tail Ok _).
refine(Yheg bs pl rows n bo arr tx log buf msg fence first mid x c child parent prev Jm Fr Pm Mx Above Name Ix _ Cx Px Own Fl Succ Ic).
now rewrite MemX,Dom,Byte.
Qed.
End QdyM.

Module QdyN.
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
Import QGw QaKh Qa4p QaG2 Qr2 QbO7 Qtj Qada QeD Qb9 Qpa QdyH QdyK QdyM QbDt Q8i QTz QdA Qas QY QT Qcz Qan QZ QaE QaD QQ Qa6 Qai QJ QN QG QdZ Qae.
Import Qbw7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjPb input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
Y6Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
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
refine(YjOT input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.

Theorem Yk5l input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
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
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
Y6Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YjGD bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z
child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J & e & r & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(YjPb input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(YaVa start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(YiIJ before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(YcYc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End QdyN.

Module QdyO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qku QzZ QdA Qgw Qia Qcc QaE Qbp QbA QN Qbh Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

 
Lemma YkM2(start s y:S)child rec parent prev rest:
YbL start s ->YRD start y ->
YaK s child rec((parent,prev)::rest) ->
YD y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->
YdV s y parent prev ->
(exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n(Y8(memory s)rec 56)<=w2n fp) ->
(forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->
YbL start y.
Proof.
intros(c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _ & _ & _ & old & _ & PBuf)
(p & b & others & root1 & stack1 & S1 & N1 & Sp1 & L1 & PB1)
(E & R & Chain)A Cur Obs(fp & Fp & Upper)Keep.
unfold YD in Ec,E,A;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(proj1 S1)as(Ep & Rp & _);unfold YD in Ep;rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind msg xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
destruct(Ypi _ _ _ _ _ NP)as(Links & _).
pose proof(Yo4 s y parent prev _ _ SpP Links Obs)as Sy.
pose proof(Ylb _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists parent,prev,rest,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1 _))))).
destruct(Yc1i _ _ _ _ _ _ _ PBuf)as(Lo & Len & Fit & _ & Tail).
split.
- exists fp;split;[exact Fp|].
assert(H:forall i,i=24 \/i=32 \/i=40 ->Y8(memory y)parent i=Y8(memory s)parent i).
{ intros i I;unfold Y8;now rewrite Keep. }
rewrite !H by tauto;lia.
- exists fp;split;[exact Fp|].
eapply YgBx;[|exact Upper].
eapply YeP3;[|exact Tail].
intros a I;apply Obs;exact(YeP2 _ _ _ _ _ _ NP I).
Qed.
End QdyO.

Module QdyP.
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
Import Qow.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz.
Import QagI Qce Qah.
Lemma YckA {F} root(start:state 64 F)key sh e q(s t:state 64 F)tag exn:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception tag exn),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(Exception tag exn),u) /\globals t=globals u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|discriminate E].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma Yk8k {F} name key tail(s t:state 64 F)w tag exn:Ya s key w ->
evaluate(Seq(Assign Global name(Var Local key))tail,s)=(Some(Exception tag exn),t) ->
evaluate(tail,set_global name(ValWord w)s)=(Some(Exception tag exn),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite K in E;destruct(is_valid_value _ _ _ _)in E;[exact E|discriminate E].
Qed.
Example creation_prefix_keeps_cont:keeps_key(strlit "cur_cont")Yme Yco=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjUL {F}(s t:state 64 F)kind:Ya s(strlit "kind")kind ->kind<>n2w 2 ->
evaluate(Yco,s)=(None,t) ->t=s.
Proof.
intros K NZ E;unfold Yco in E;cbn[drop_declarations Yh guestFn_finish_child body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(Off:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
rewrite Off in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as <-;reflexivity.
Qed.
Theorem YlU2 {F} (s t:state 64 F)child rec parent previous kind msg tag exn :
code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous kind msg -> (kind=n2w 2 ->forall en:state 64 F,reached finish_body s Yco en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->
YeI Yco en(rec+n2w 8)%w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(Exception tag exn),t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) \/ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent & Prev & Kind & Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YckA _ _ _ _ _ _ _ _ _ _ Path E)as(r & z & R & Step & Body & M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(YckA _ _ _ _ _ _ _ _ _ _ Path Body)as(c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YckA _ _ _ _ _ _ _ _ _ _ site E)as(val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YckA _ _ _ _ _ _ _ _ _ _ Path Body')as(refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YckA _ _ _ _ _ _ _ _ _ _ Path Body')as(val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind")kind /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>change q with Yco in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(Yco,entry))as[r mid]eqn:Pre in Body';destruct r as[v|].
{ injection Body' as -> End;left.
assert(G:globals t=globals mid)by congruence;rewrite G,(Yao _ _(proj2 active_writer_table)(Yco,entry)Code creation_prefix_keeps_cont _ _ Pre);exact Rec. }
right.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylc(strlit "rec")Yco eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylc(strlit "parent")Yco eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ destruct(decide(kind=n2w 2))as[Create|Ord];[|rewrite(YjUL entry mid kind K Ord Pre);exact Prev].
unfold Yj;rewrite(YgH Yco entry(rec+n2w 8)%w Code(ParentSlot Create entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (Yco,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(Yk8k _ _ _ mid _ _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in *.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YDy pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(YaNS st last _(eq_trans Cm Code)Body')as(Gev & Gcur);
assert(G:globals t=globals last)by congruence;rewrite G,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdyP.

Module Qba5.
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
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qao Qaa Qab QbA QcK QcZ Qqk QwA Qah ProtectedGlobal Qce.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import SourceSemantics.
Import QaQ Qaj QcW QcB QXP Qku QbE QMl Qcz QjZ QG Qbj Qa5 QIK QaL QbQ QYc QY Qa1.

Import QakW QS7 QwM Qm5 Qad.
Import Q1S QRb Qd6 QdX Qjq Qae Qac.
Import lemmas.

 



 



Import QdC Qau Qld QlF Qdd QjC Qj5 Qax QqB QqC Qcu Qah Qdc Qaf.
 
Lemma Yek2 {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(Yco,sn)=(r,mid) ->
FLOOKUP(globals mid)(strlit "frame_mem_ptr")=FLOOKUP(globals sn)(strlit "frame_mem_ptr").
Proof. intros C E;refine(Yao _ YfIM _(Yco,sn)C _ r mid E);vm_compute;reflexivity. Qed.
Lemma YfK2 {F}(sn mid:state 64 F)cap:code sn=Yi ->YdS cap(globals sn) ->
evaluate(Yco,sn)=(None,mid) ->YdS cap(globals mid).
Proof.
intros C O E;refine(YXc Yco sn mid cap None C _ _ _ O E Logic.I);[vm_compute;reflexivity|vm_compute;reflexivity|].
intros k I;revert k I;apply(forallb_forall(fun k=>keeps_key k(fun _=>true)Yco));vm_compute;reflexivity.
Qed.



 



Import QmL QTh QAo QgW.
 



 



Import QLN QcA QiB Qjv Qf9 QcS Qbi Qdw.
 
Definition YbE4(p:prog 64):=match p with
|Seq(Assign Global k(Var Local x))_=>bool_decide(k=strlit "ev") && bool_decide(x=strlit "parent")
|_=>false end.
Example creation_rest_heap_checks:
forallb(YaE YbE4 QiB.writer_family)(functions guestAst)=true /\
forallb(YaE YbE4 Yjl)(functions guestAst)=true /\
excludes_site YbE4 Yjl Yf2=true /\
YbE4 QG.entry_call=false /\YbE4(Seq Yf2 YpC)=false /\
YbE4 YKA=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgaA input ctxt s0 k fin sn mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Qcz.finish_body fin ->
lreach(Yh guestFn_finish_child)fin Yco sn ->evaluate(Yco,sn)=(None,mid) ->
exists hp,Yo mid hp /\w2n hp<=scratchStart.
Proof.
intros D start Hit Lsn Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|
exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct creation_rest_heap_checks as(Writers & Init & First & Entry & Main & Obs).
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _(YfKQ fin sn mid Lsn Run)))as At.
destruct(Ya0j start mid YbE4 YKA M(Yad _ _ _ D)Writers Init Entry Main First Obs At)
as(hp & H & _ & Bound & _).
exists hp;exact(conj H Bound).
Qed.




 



Import Qb9w QZe QBT QQv Qv2 QPa QbV QMn QaV.
Lemma YehY f:Yy4 f=finish_stack ->f=strlit "stack_push".
Proof.
unfold Yy4;destruct(YaA7 f);[discriminate|];destruct(Ydv YajA f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "memcpy"));[discriminate|];destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma YehX f:Yy4 f=finish_copy ->f=strlit "memcpy".
Proof.
unfold Yy4;destruct(YaA7 f);[discriminate|];destruct(Ydv YajA f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|].
destruct(bool_decide(f=strlit "memcpy"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma Ydne f:Yy4 f=finish_exception ->f=strlit "frame_exception".
Proof.
unfold Yy4;destruct(YaA7 f);[discriminate|];destruct(Ydv YajA f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"));[discriminate|].
destruct(bool_decide(f=strlit "frame_exception"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|discriminate].
Qed.

 
End Qba5.

Module QdyQ.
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
Import Qpa QTz QdA QbM Qh8 QT Qyl Qah Qa2 QeO QfF Qcz QdyP QPg QuS QZ QbF Qap QaE Qba5 QQ QAF ProtectedGlobal Qcf QJ Qac QbA QN Qbh QhH Qav Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation key := (strlit "frame_mem_ptr").
Definition YbXe(p:prog 64):=forall(s t:S)ex,code s=Yi ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.

Lemma YikO k sh e p:YbXe p ->YbXe(Dec k sh e p).
Proof.
intros IH s t ex C Run.
destruct(YckA _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(x & u & _ & _ & Body & G).
rewrite G;exact(IH(set_var k x s)u ex C Body).
Qed.

Lemma cursor_seq p q:@ProtectedGlobal.global_frame key HostMemory.HostMemory p ->
YbXe q ->YbXe(Seq p q).
Proof.
intros K IH s t ex C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:E in Run.
- injection Run as -> ->;exact(K _ _ _ C E).
- rewrite(IH u t ex(eq_trans(evaluate_code_invariant _ _ _ _ E)C)Run);exact(K _ _ _ C E).
Qed.

Lemma YiKQ:YbXe Qcz.finish_body.
Proof.
change(YbXe(Yh guestFn_finish_child));rewrite finish_body_shape.
do 11 apply YikO.
apply cursor_seq;[exact(fun s t r C E=>Yek2 s t r C E)|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq.
- refine(YbD _ _(Ybw key 14)_ _);vm_compute;reflexivity.
- change(YbXe YiF);intros s t ex C Run.
exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)s t ex C Run).
Qed.

Lemma YhXc: @ProtectedGlobal.global_frame key HostMemory.HostMemory Ywz.
Proof. refine(YbD _ _(Ybw key 8)_ _);vm_compute;reflexivity. Qed.

Lemma YhXb {F}(s t:state 64 F)ev rec:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya0 t ev rec ->
evaluate(Ywz,s)=(None,t) ->
YD s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
forall i,i=24 \/i=32 \/i=40 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).

destruct(Ynl en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_ & Keep).
refine(conj A(conj C _)).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros j H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
Qed.

Lemma YkM7(start x en z y:S)child rec p r kind m tail:
YbL start x ->Yq9 x en child rec p r kind m tail ->
YjD x en ->mapped en ->
((exists rv,evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z) \/
exists ex h u,evaluate(Qcz.finish_body,en)=(Some(Exception(strlit "EvmErr")ex),z) /\
Yl h=Yl z /\evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
exists fp,FLOOKUP(globals y)key=Some(ValWord fp) /\w2n(Y8(memory x)rec 56)<=w2n fp.
Proof.
intros(c & rc & rest & rt & st & ((Ec & Rc & _) & _) & _ & Sp & _ & _ & _ & old & Fp & PBuf)
((E & R & Chain) & _ & _ & Fr & Lo & Gap & _ & _ & _ & _ & Cur & _) (High & Keys & _)M
[(rv & Call & End)|(ex & h & u & Call & H & Catch & U)].
- exists(Y8(memory x)rec 56);split;[|lia].
rewrite(f_equal globals End:globals y=globals z),(proj1(YcQm en z rec rv(proj1 M)Cur Call)).
unfold Y8;rewrite High;[reflexivity|].
change(w2n Yy)with scratchStart;rewrite Yq by(pose proof(w2n_lt child);lia);lia.
- unfold YD in Ec,E;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(Yc1i _ _ _ _ _ _ _ PBuf)as(_ & _ & _ & Bound & _).
exists old;split;[|exact Bound].
assert(C:code h=Yi)by(rewrite(f_equal code H:code h=code z);exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))).
rewrite(f_equal globals U:globals y=globals u),(YhXc h u None C Catch),(f_equal globals H:globals h=globals z),
(YiKQ en z ex(proj1 M)Call),Keys by(cbn;tauto);exact Fp.
Qed.
End QdyQ.

Module QdyR.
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

Import Qku QbpP QbaZ Qr2 Qtj Qpa QdyO QdyQ QabQ QTz QdA QY Qh8 Qfq Qcz QiR Qoc QZ Qdi Qa1 Qbj QaD Qa5 QQ QbS QcO Qcf QJ Qac QbA QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Yh2D(x y:S)j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YRD start y ->w2n msg+176<=scratchStart ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
forall i,i=24 \/i=40 ->Yj z p i=Yj en p i) ->YbL start y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Small Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).

assert(Cursor:exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n(QbA.Y8(memory x)rec 56)<=w2n fp).
{ refine(YkM7 start x en z y child rec p r kind m tail Bank Parent Protection Me _).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- left;exists rv;exact(conj Call(eq_trans End Back)).
- right;exists exn,h,u;exact(conj Call(conj H(conj Catch(eq_trans End U)))). }
assert(Return:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->YbL start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & Len & _).
assert(St:Yce y).
{ pose proof Next as(c & d & rest & rt & st & V & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exists c,d;exact(conj Fr(conj(Ycz y c d V)(conj Gap(proj1 V)))). }

pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Cells.
destruct(Ybyv en z y p r bs tx msg fence first Small(YP _ _ _ _ Call Me)St Suffix Exit)
as(((Act & Cur & Stack) & Obs & _) & _).
pose proof Parent as(Chain & _ & _ & _ & Lo & ChildGap & Above & Fr & Gap & _).
refine(YkM2 start x y child rec p r tail Bank Next Chain Act Cur _ Cursor _).
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia.
- intros i I;change(Yj y p i=Yj x p i).
transitivity(Yj z p i).
+ destruct Suffix as[Ez|(h & u & H & Catch & U)].
* exact(f_equal(fun st:S=>Yj st p i)Ez).
* assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YP _ _ _ _ Call Me)).
assert(StU:Qcf.Ya0 u p r).
{ change(Qcf.Ya0(Yl u)p r);rewrite <-U;exact(conj Act(conj Cur Stack)). }
exact(eq_trans(f_equal(fun st:S=>Yj st p i)U)
(eq_trans(proj2(proj2(YhXb h u p r Mh Fr Gap StU Catch))i I) (f_equal(fun st:S=>Yj st p i)H))).
+ transitivity(Yj en p i).
* destruct I as[->|[->| ->]];[apply Cells;auto|exact Len|apply Cells;auto].
* apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QdyR.

Module QdyS.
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
Import QGw QaKh QaW0 QbwU Qb3X QbYu Qr2 Qtj QnJ Q4v Qpa QdyF QdyN QdA Qas QT Qan Qdi Qa1 Qbj QaD Qa5 QQ Qa6 Qab Qai QJ Qaa QN QG QdZ.
Import Qku QdyR Qbw7 QTz Qh8 Qcz QiR Qoc Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiLq input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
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
YRD start post ->w2n msg+176<=scratchStart ->
evaluate(YU,dec_clock pre)=(None,post) ->Yal Yap post=true ->
YbM(dec_clock pre)post j ->YbL start post /\Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Next Small Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(YbGM input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).

enough(Callbacks: (forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock pre)Ybv mid ->Yl mid=Yl pre ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD pre en ->
Yq9 pre en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
Y6Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z p)).
{ assert(Y:YbL start post).
{ refine(Yh2D start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Before After Low Addr Bank Next Small Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj2(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
split;[exact Y|].
refine(Yh25 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Before After Low Addr Bank Y Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj1(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(YbY3 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
refine(Yk5l input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary).
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End QdyS.

Module QbeO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY Qel QoU QZ Qap Qf7 Qbp QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Definition YNj(ev rec p:word 64):=
w2n rec+104<=w2n p /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136.

Theorem Yc0P {F}(x y:state 64 F)ev rec:
YG ev ->Ycp y ev rec ->
(forall p,YNj ev rec p ->memory y p=memory x p) ->
(forall b len,YcJ y ev b len ->YcJ x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w cap) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros(_ & Roof & _) (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (l & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _)Kp.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;unfold YNj;rewrite Off by lia;lia).

assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w c) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as <-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;unfold YNj;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;unfold YNj;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d & k & n & o & c & S0 & K & N & O & C & Rest)|(v & c & S0 & D & Size & More)].
- rewrite Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;unfold YNj;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite <-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.
End QbeO.

Module Qa5K.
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

Import QbeO QbM Qh8 Qah QeO QfF QZ QbF Qap QaE QQ Qcf QN QhH Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yax5(ev rec p:word 64):=
YNj ev rec p \/w2n p=w2n ev+8 \/w2n p=w2n ev+232.

Lemma YboP {F}(s t:state 64 F)ev rec:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya0 t ev rec ->
evaluate(Ywz,s)=(None,t) ->
YD s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
forall a,Yax5 ev rec a ->memory t a=memory s a.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).

destruct(Ynl en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_ & Keep).
refine(conj A(conj C _)).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros p H;unfold Yax5,YNj in H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
End Qa5K.

Module Qba6.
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
Import Qb9 Q9E Qbpz QY QU Qm5 QZ Qap Qf7 Qm4 QQd QdL QQ QTV QeX QN Qaq Qbev QaxV.
Import QaMW QbX6 Qa05 QbeI QjA Qad Qbf QmP.
Open Scope N_scope.
Local Opaque Yi evaluate.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YbcJ(u t:S)parent(hp:word 64):Prop:=
(forall b len,Yef t parent b len ->Yef u parent b len \/w2n hp<=w2n b) /\
exists l,Yj u parent 88=panSem.Word l /\Yj t parent 88=panSem.Word l /\
forall top,Yo t top ->Yauh u t l(w2n hp)top.

Theorem YgVz(u t:S)cursor child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yc0,u)=(None,t) ->
YaPc u ->Yo u cursor ->YbcJ u t parent cursor ->
YaUR u t bs tx msg fence first parent cursor.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run Big H(Del & l & Slot & End & Origin).
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & _ & MF & FH & _).
destruct(YabK u t hp M Ptr Al Limit Run)as(top & P & A & Span).
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(Yaxx u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
assert(cursor=hp)by(unfold Yo in H;rewrite Ptr in H;now injection H);subst cursor.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Post:Yf5 t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(Yqk u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
(proj1 L)P A Span _ _ D B Keep);refine(YbRb u t None _ _(proj1 M)Run);cbn;auto. }
split;[exact Del|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as <-.
destruct(Origin top P data cap Data Size Small)as[(D0 & C0)|(Low & Fit & Wide & Large)].
- left;auto.
- right;split;[exact Low|split;[exact Wide|]].
destruct Large as[Large|Tiny].
+ exact(proj2(Yb8Z u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data(8*cap)
(proj1 L)Post Low ltac:(lia)Fit)).
+ exfalso;destruct Pk as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d & _ & _ & Q & (W & _) & _) & _).
rewrite Slot in Q;injection Q as <-.
exact(Big parent(proj1(proj1 I))l d Slot W Tiny).
Qed.
End Qba6.

Module Qbir.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QzZ QaGf Qax2 Q4v Qgw Qia QoU QZ Qf7 Qcc QaE QbS Qbp Qt3 Qcf QeX QN Qbh Qjp Qad QnQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import QbYy QabQ Qa5K QbeO Qpa QdA QQ QY Qap Qae Qb8 QcO QTj Qkv QeJ Qba6 QaMW Qac Qfq Qh8.

Definition Ybj8(s z:S)ev(hp:word 64):Prop:=
forall b len,YcJ z ev b len ->YcJ s ev b len \/w2n hp<=w2n b.

Lemma Yh59(s z:S)ev hp last:
Yo z last ->YbcJ s z ev hp ->Ybj8 s z ev hp.
Proof.
intros Hp(Del & v & Pre & Post & Vec)b len[I|(l & cap & Slot & Data & Size & Small & Low & Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec last Hp b cap Data Size Small)as[(D & C)|(Above & _)];[|now right].
left;right;exists v,cap;auto 8.
Qed.

Lemma YjUa(start s en z t:S)child top ev rec tail bs tx msg fence first hp:
YuN start s bs tx msg fence first ->
YuN start t bs tx msg fence first ->
YaK s child top((ev,rec)::tail) ->YjD s en ->
Yek bs tx msg fence first s ->Yq6 s ->Yo s hp ->
w2n msg+176<=scratchStart ->mapped z ->
(Yl t=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl t=Yl u) ->
YHj en z ev rec bs tx msg fence first ->
Ybj8 s z ev hp ->Yq6 t.
Proof.
intros(((c & r & frames & root & stack & Live & Nest & Ch & _) & X) & CR)
(((e & q & rest & rt & st & Post & Nt & Sp & _) & Xt) & _)Current(High & _)Read Old Hp Low M End Exit Origin.
pose proof(proj1 Post)as(E & R & _).
destruct(YaJ _ _ _ Nt)as((Fr & Gap & _) & _).
assert(St:Yce t).
{ exists e,q;exact(conj Fr(conj(Ycz t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt & T) & _).
destruct(Ybyv en z t ev rec bs tx msg fence first Low M St End Exit)as((New & Obs & _) & _).
pose proof New as(A & B & _);unfold YD in A,E.
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold YD in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(Ylb s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((l & X0) & _).
refine(ordered_pop s t c r ev rec tail root stack bs tx msg fence first hp Current Nest
(proj1(proj2 X0))Old Read(CR c r _ Current)Hp New _ _).
- pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
change(w2n Yy)with scratchStart in High.
pose proof(Ycz t ev rec Post).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros a(Hit & Diff);rewrite(Obs a(conj Hit Diff));apply High.
destruct Hit as[(i & I & ->)|Above];[rewrite Yq by lia|];lia.
- intros b len Alloc;apply Origin.
refine(proj1(Yc0P z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
+ now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+ assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya0 u ev rec)by(change(Ya0(Yl u)ev rec);now rewrite <-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YboP h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
Qed.
End Qbir.

Module Qa4s.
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
Import QOF QaKh Qa5K QY Qh8 Qf7 QaE QQ QbS Qcf Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition return_view(s:S)ev rec:Prop:=
exists(z:S)l,Ycp z ev rec /\Yj z ev 88=panSem.Word l /\YBC z ev rec l /\
forall a,Yax5 ev rec a ->memory z a=memory s a.

Lemma YbAS(s t:S)ev rec:
(forall a,Yax5 ev rec a ->memory t a=memory s a) ->
return_view t ev rec ->return_view s ev rec.
Proof.
intros Keep(z & l & F & Slot & Bank & Words).
exists z,l;refine(conj F(conj Slot(conj Bank _)));intros a W;rewrite Words,Keep by exact W;reflexivity.
Qed.

Lemma YfwG(start y z:S)bs pl rows n bo arr tx log buf address msg fence first lo:
YzF bs pl rows n bo arr tx log buf address msg fence first lo start y ->
(Yl y=Yl z \/
exists(h u:S),mapped h /\Yl h=Yl z /\evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
forall ev rec,YD z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros(((((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev & Cur & _).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l & _ & (Full & _) & Bank & Slot) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Obs:YD z e /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
forall a,Yax5 e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h & u & M & H & Run & Y)].
- unfold YD;rewrite <-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya0 u e r)by(change(Ya0(Yl u)e r);rewrite <-Y;exact St).
destruct(YboP h u e r M Fr Gap Su Run)as(Ah & Ch & Words).
unfold YD;rewrite <-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae & Cr & Words);unfold YD in Ae,A;rewrite A in Ae;injection Ae as <-;rewrite C in Cr;injection Cr as <-.
exists y,l;auto.
Qed.
End Qa4s.

Module QbDu.
Import alignment.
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

Import QcH Qakg Qf3 Q1H QaUz QCE Qas QY QatP QoU QaE QaD Qv3 QN Qaq Qad Qbo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Ybfz(x y:state 64 F)ev:Prop:=
(forall b len,YcJ y ev b len ->YcJ x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w cap) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w cap).

Lemma Ye1h(en u:state 64 F)ev hp stop:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YD en ev ->YD u ev ->
table_heap_frame en u hp stop ->
(forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) ->
(exists ws item,YaA en ws item) ->Ybfz en u ev ->
Good en ->Good u.
Proof.
intros Before After A Ev Step Keep(ws & item & Old) (Alloc & Header) ((Logs & Active) & Clear & Capacity).
pose proof Step as[Ptr Hb Align Span BG TG D B0 Words].
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)
by(intros k I;apply Keep;now right).
assert(Id:forall e,YD u e ->e=ev).
{ intros e Ae;change(YD u ev)in Ev;unfold YD in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor & owns & R & Has).
split;[exact Floor|exists owns;split;[|exact Has]].

exact(YsX en u bs tx msg fence first owns hp stop R Step).
- intros e Ae;rewrite(Id e Ae).
destruct(YJ1 en en ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L & Rows & Sep).
refine(Y1F u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).

+ exact(Yv0 en u hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Step J Before After).
+ intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(w & q & b & len & c & k & Cache & Hit & Rest).
assert(New:YaA u ws item).
{ destruct Old as(h & H & Al & Max & Low & R).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj Low _)))).
refine(Yh4 en u _ stop ws item R(proj1 Span)_ D B0 _).
- apply Keep;now left.
- intros b0 n0 p Seg Fit;apply Words.
pose proof(Ykw en _ ws item Low R b0 n0 Seg)as(_ & _ & End).
unfold YA in Fit;lia. }
destruct(live_cache_unique u ws item w q New Cache)as(-> & ->).
apply(Clear ev A);exists ws,item,b,len,c,k;exact(conj Old(conj(Alloc b len Hit)Rest)).
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End QbDu.

Module QbG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbeO QbDu QY QZ Qap Qf7 QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Definition Yabs(ev rec l p:word 64):=
w2n rec+104<=w2n p /\ w2n p+8<=w2n l+24 /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136.

Lemma Ybj6 {F}(x y z:state 64 F)ev rec l:
YG ev ->Ycp z ev rec ->
Yj z ev 88=panSem.Word l ->
(forall p,YNj ev rec p ->memory z p=memory y p) ->
(forall p,Yabs ev rec l p ->memory y p=memory x p) ->
Ybfz x y ev.
Proof.
intros(_ & Roof & _) (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (v0 & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _)Slot0 Post Kp.
rewrite Slot0 in Read;injection Read as <-.
specialize(Head l Slot0).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Read:Yj y ev 88=panSem.Word l).
{ unfold Yj;rewrite <-Post by(unfold YNj;rewrite Off by lia;lia);exact Slot0. }
assert(InitY:Yj y ev 136=panSem.Word tab).
{ unfold Yj;rewrite <-Post by(unfold YNj;rewrite Off by lia;lia);exact Init. }
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;unfold Yabs;rewrite Off by lia;lia).

assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w c) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as <-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;unfold Yabs;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;unfold Yabs;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d & k & n & o & c & S0 & K & N & O & C & Rest)|(v & c & S0 & D & Size & More)].
- rewrite InitY in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;unfold Yabs;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite <-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.
End QbG7.

Module QdyT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaMW QaSl QY QT Qah QU Qce Qm5 Qap QaE QaL Qdf QQ QXO QxN Qab Qaf Qbb8 QJ Qbv Qac Qag Qj6 Qkr QbmP QN QaO Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YkNr {F}(start s t:state 64 F)parent hp l(P:footprint):
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached Yc0 start Yrt s ->Yiy s parent P ->
Yj s parent 88=panSem.Word l ->
evaluate(Yrt,s)=(None,t) ->
forall stop,Yo t stop ->Yauh s t l(w2n hp)stop.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Slot Run.
set(I:=fun u:state 64 F=>Yiy u parent P /\Yj u parent 88=panSem.Word l /\
forall h,Yo u h ->Yauh s u l(w2n hp)h).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned & L & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem.
split;[exact(YdJ8 x y parent P Mem Owned)|split;[unfold Yj;now rewrite Mem|]].
intros h H;unfold Yo in H;rewrite(f_equal snd Data:globals y=globals x)in H.
apply(YcE4 s x y l _ h h(Keep h H)(N.le_refl _));intros;unfold Yj;now rewrite Mem. }
enough(Post:I t)by exact(proj2(proj2 Post)).
refine(Yb6S Yc0 start I YbgX YUN Same eq_refl _ s None t At(conj Initial(conj Slot(fun h _=>YbAR s l _ h)))Run Logic.I).
unfold YUN,Yb20;cbn[fst snd];apply YadS.
- apply YaYm;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned & SlotX & Origin)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached Yc0 start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(YaxH start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YcfF en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|split].
* unfold Yj;rewrite(Cells _ Pub);exact SlotX.
* intros stop Pt.
refine(Yfhn s en z parent l(w2n hp)cursor stop(fun _=>False)entry rv
Mx Fr Earg Lg SlotX Ord _(Origin cursor H)Pt Body).
destruct Owned as(l0 & data & n & cap & L & V & Low & Gap & Pos & Fit & Span & _).
rewrite SlotX in L;injection L as <-.
exists data,n,cap;refine(conj H(conj Hi(conj V(conj Pos(conj Fit(conj Low(conj Gap(conj Span _)))))))).
intros a Bad;contradiction.
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(YmM 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YBX F _ Yx(fun _=>false)_ _ _ x z r(YN _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QdyT.

Module Qbw8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbrG QY QT QU QTi Qxo Qyr QZ Qap QQ Qab Qac QjA QN QwF QaxV Qad QjT QLZ Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.

Theorem Yhlz {F}(s t:state 64 F)ev tab keys nodes ord cap size stride hp rv:
mapped s ->YG ev ->Ya s(strlit "dst")tab ->
Ymt s tab keys nodes ord cap size stride ->Yrn tab keys nodes ord ev stride cap ->
Yj s ev 136=panSem.Word tab ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
(forall base len,Yef t ev base len ->Yef s ev base len \/w2n hp<=w2n base) /\
(forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
Proof.
intros M Fr Dst R(O1 & O2 & O3 & O4 & O5)Pub H Al Max Run.
set(P:=fun x:state 64 F=>
(forall base len,Yef x ev base len ->Yef s ev base len \/w2n hp<=w2n base) /\
(forall a,w2n tab+88<=w2n a ->memory x a=memory s a) /\
exists h,Yo x h /\aligned 3 h /\w2n hp<=w2n h<=w2n Yy).
enough(Post:P(Yl t))by exact(conj(proj1 Post)(proj1(proj2 Post))).
refine(YbAB s P(proj1 M)_ t rv Run _).
2:{ split;[intros;now left|split;[intros;reflexivity|exists hp;exact(conj H(conj Al(conj(N.le_refl _)Max))) ]]. }
intros entry finish v At Set_(Origin & Old & cursor & Ptr & A & Gain).
destruct(YapF s entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
pose proof(Ydrj s entry tab keys nodes ord cap size stride M Dst R At)as Re.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory finish a=memory entry a).
{ intros a Above;apply(YaqO entry finish tab keys nodes ord key a cap size stride(Word val)v Re Me T K V Set_);
[change(w2n Yy)with scratchStart;lia|unfold YEm,Ysv;repeat split;right;lia]. }
assert(High:w2n tab+88<=w2n(ev+n2w 136)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Slot:Yj entry ev 136=Word tab)by(unfold Yj;rewrite <-Pub;exact(Old _ High)).
assert(Slot':Yj finish ev 136=Word tab)by(unfold Yj;rewrite Keep by exact High;exact Slot).
split.
- intros b len Seg.
destruct(Yent entry finish tab keys nodes ord key ev cursor cap size stride(Word val)v
Re Me T K V Set_ Ptr Slot Slot' b len Seg)as[Prev|New];[exact(Origin b len Prev)|right;lia].
- split.
+ intros a Above;exact(eq_trans(Keep a Above)(Old a Above)).
+ destruct(Y9X(Yh guestFn_htab_set)entry finish cursor _ ltac:(vm_compute;reflexivity)
Me Ptr A(proj2 Gain)Set_ Logic.I)as(top & Pt & Aligned & Span).
exists top;refine(conj Pt(conj Aligned _));lia.
Qed.
End Qbw8.

Module Qbw9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaMW QaSl QY QT Qah QU Qce Qm5 Qap QaE QaL Qdf QQ QXO QxN Qab Qaf Qbb8 QJ Qbv Qac Qag Qj6 Qkr QbmP QN QaO Qad Qae.
Import Qba6 QdyT Qbw8 QaxV Qf7 QaiR QBm QCq QeX QjA Qyr QZ QwF.
Import SourceSemantics.
Import Qbiq.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.

Theorem Yjzy(start s mid en t:state 64 HostMemory.HostMemory)parent previous hp dst rv:
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
reached Yc0 start Yrt s ->
mapped s ->Yo s hp ->aligned 3 hp ->Ycp s parent previous ->
evaluate(Yrt,s)=(None,mid) ->
(forall a,a<>(parent+n2w 96)%w ->memory en a=memory mid a) ->
globals en=globals mid ->memaddrs en=memaddrs mid ->
mapped en ->Ya en(strlit "dst")dst ->Yj en parent 136=panSem.Word dst ->
evaluate(Yh guestFn_htab_union_into,en)=(Some(panSem.Return rv),t) ->
YbXA t parent /\YbcJ s t parent hp.
Proof.
intros M Fr Ev H Max At Ms Hs Al(tab & k & n & o & cap & size & stride & Sl & Ready & Order & Own & Gap & Above & _)
Loop Store G D Me Dst Target Union.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Own as(l & data & count & c & Slot & Vec & Low & End & Pos & Fit & Room & Sep).
specialize(Above l Slot).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(Y28 s parent hp tab k n o cap size stride Hs Ready Order)as Band.
assert(Safe:forall a,Yxm s tab parent a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|A]];try(rewrite Off by lia;right;lia);specialize(Band a A);lia. }
destruct(YbOx start s mid parent hp(Yxm s tab parent)M Fr Ev H Max Safe
(or_introl eq_refl)At Own Loop)as(_ & Keep).
assert(High:forall a,Yxm s tab parent a ->memory en a=memory s a).
{ intros a Cell;rewrite Store;[exact(Keep a Cell)|].
intro E;subst a;destruct Cell as[Eq|[Eq|A]].
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- specialize(Band _ A);rewrite Off in Band by lia;change(w2n hp<=scratchStart)in Max;lia. }
assert(SlotE:Yj en parent 136=panSem.Word tab)by(rewrite <-Sl;apply High;right;now left).
rewrite SlotE in Target;injection Target as <-.
destruct(Y9X Yrt s mid hp None ltac:(vm_compute;reflexivity)Ms Hs Al Max Loop Logic.I)
as(cursor & Ptr & Align & Span).
assert(He:Yo en cursor)by(unfold Yo;rewrite G;exact Ptr).
assert(Re:Ymt en tab k n o cap size stride).
{ refine(YSZ s en tab k n o cap size stride Ready _ _ _).
- rewrite D;exact(proj1(evaluate_invariants _ _ _ _ Loop)).
- intros low(h & Ph & B);unfold Yo in Hs;rewrite Hs in Ph;injection Ph as <-.
exists cursor;split;[exact He|lia].
- intros;apply High;right;now right. }
destruct(Yhlz en t parent tab k n o cap size stride cursor rv Me Fr Dst Re Order SlotE He Align(proj2 Span)Union)
as(Origin & Upper).
split.
{ refine(YdPS t parent tab k n o cap size stride _(proj1(YenC en t tab k n o cap size stride rv Me Dst Re Union))).
unfold Yj;rewrite Upper by(rewrite Off by lia;lia);exact SlotE. }
split.
- intros base len Seg;destruct(Origin base len Seg)as[Prev|New];[left|right;lia].
refine(YAS s en parent tab base len Sl _ _ Prev).
+ apply High;right;now left.
+ intros i I;apply High;right;right;left;rewrite Yq by(pose proof(w2n_lt parent);cbn in I;lia);cbn in I;lia.
- exists l;split;[exact Slot|split].
+ unfold Yj;rewrite Upper by(rewrite Off by lia;lia);rewrite <-Slot;apply High;now left.
+ intros top Pt.
destruct(Y9X(Yh guestFn_htab_union_into)en t cursor _ ltac:(vm_compute;reflexivity)
Me He Align(proj2 Span)Union Logic.I)as(h & Ph & _ & Grow).
unfold Yo in Ph,Pt;rewrite Pt in Ph;injection Ph as <-.
refine(YcE4 s mid t l _ cursor top _(proj1 Grow)_).
* refine(YkNr start s mid parent hp l(fun a=>a=(parent+n2w 88)%w)M Fr Ev H Max _ eq_refl At _ Slot Loop cursor Ptr).
-- intros a ->;right;rewrite Off by lia;lia.
-- exists l,data,count,c;refine(conj Slot(conj Vec(conj Low(conj End(conj Pos(conj Fit(conj Room _))))))).
intros a Eq;apply Sep;now left.
* intros i I;unfold Yj;rewrite Upper by(rewrite Yq by(pose proof(w2n_lt parent);lia);lia).
apply Store;intro Eq;apply(f_equal w2n)in Eq;rewrite Off,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbw9.

Module QdyU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qnr QaB QaMW Qba6 Qbw9 QaSl QY QoZ QT Qah Q82 Qce Qm5 Qap Qf7 Qak QaE Qdf QQ Qab QaH Qsl Qaf QJ QbA Q3t QjA Qkr QN Qay QaO Qhz Qad Qav Qae.
Import Qbiq.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match Ywg with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.

Lemma YkG5(start s t:S)parent previous hp rv:
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
reached Yc0 start YSV s ->Yo s hp ->aligned 3 hp ->Ycp s parent previous ->
evaluate(YSV,s)=(Some(panSem.Return rv),t) ->YbXA t parent /\YbcJ s t parent hp.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Ybqa _ _ _ _ _ _ _ _ _ At Run)as(x1 & u1 & A1 & B1 & Me1 & G1 & D1 & E1).
destruct(Ybqa _ _ _ _ _ _ _ _ _ A1 B1)as(x2 & u2 & A2 & B2 & Me2 & G2 & D2 & E2).
destruct(Ybqa _ _ _ _ _ _ _ _ _ A2 B2)as(x3 & u3 & A3 & B3 & Me3 & G3 & D3 & E3).
destruct(Ybqa _ _ _ _ _ _ _ _ _ A3 B3)as(x4 & u4 & A4 & B4 & Me4 & G4 & D4 & E4).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq Yrt Ywg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Yc0 start(Seq Yrt Ywg)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(Ydl Yrt Ywg _ _ _ ltac:(intros a b v E;exact(YfQ Yrt eq_refl a b _ E))B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.

pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcM _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(Ya0E _ _ _ _ _ _(Ydy mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaB union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YoG in End;subst u4.
destruct(YaQ YI union_site b)as(j & W).
destruct(YBG _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached Yc0 start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).

assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yajn start en parent dst(proj1 M)Ev AUbody D)as(caller & _ & Mem & _ & Eq).
assert(Target:Yj en parent 136=panSem.Word dst).
{ unfold Yj;rewrite Eq,Mem;apply QbA.loaded_word. }
assert(Fe:Ycp entry parent previous).
{ refine(YmX s entry parent previous Full eq_refl _ _);intros;assumption || reflexivity. }
pose proof(Yjzy start entry mid en fin parent previous hp dst val M Fr Ev Hp Hi ALoop Men H Al Fe Loop Cell Ge De
(path_mapped _ _ _ _ M AUbody)D Target Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
unfold YbXA,YbcJ,Yef,Yauh,Yj,Yo in Post|-*.
rewrite Mt,Gt;exact Post.
Qed.
End QdyU.

Module QbTA.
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
Import Qnr QaMW Qba6 QdyU Qr1 QY QT QU Qm5 QZ Qap Qf7 QacI QQ QqM Qab QaH Qbq QJ QaS Q3t QeX QjA Qaa QN QyE Qay Qbpo QKb Qhz Qad Qbl Qae.
Import Qbiq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ye1d(s t:S)parent prec hp0 child:
mapped s ->YG parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->
Yo s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->Ycp s parent prec ->
evaluate(Yc0,s)=(None,t) ->YbXA t parent /\YbcJ s t parent hp0.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbQ9 Yc0 s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaQ YI Yc0 s)as(k & W).
destruct(YBG _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & Lk & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=YaLl s child)in *;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:Yali parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,YaLl;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdbN en z parent child rv(proj1 Me)Evc Chc Sep)as(u & last & Cut & Mz & Gz & Dz & Bz & Cu & _ & At & _).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Yca en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yn _ _ _ _ _ _ Visit At)as Au.
destruct(Yccd s u parent child YSV(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep & G & _ & _).
pose proof(YbN _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.

pose proof Fr as(Pf & _ & _);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YzZ parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YzZ parent(parent+n2w 136)%w /\YzZ parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaG low(globals s) ->YaG low(globals u))by(intros low Lw;unfold YaG in *;rewrite G;exact Lw).

assert(KO:forall a,YdW s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YaI9 s parent prec hp0 a(Yev _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(YmX s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yo u hp0)by(unfold Yo;rewrite G;exact H0).
destruct(YkG5 s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as(Extent & Del & l & Slot & End & V).
assert(Post:YbcJ s last parent hp0).
{ destruct Pk as(tab & keys & nodes & ord & cap & size & stride & Sl & _ & (_ & _ & _ & _ & Top) & _).
split.
- intros b len Seg;destruct(Del b len Seg)as[Old|New];[left|now right].
refine(YAS s u parent tab b len Sl(Keep _(proj1 H136))_ Old).
intros j J;apply Keep,Num;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia).
cbn in J;intuition lia.
- unfold Yj in Slot;rewrite Keep in Slot by exact(proj2 H136).
exists l;split;[exact Slot|split;[exact End|]].
assert(K:forall i,List.In i[0;8;16] ->Yj u l i=Yj s l i).
{ intros i I;apply KO;right;exists l;split;[exact Slot|exists i;auto]. }
intros top H d c D C Small;specialize(V top H d c D C Small).
rewrite(K 0 ltac:(cbn;auto)),(K 16 ltac:(cbn;auto))in V;exact V. }
split;[unfold YbXA,Yef,Yj,Yo in Extent|-*;cbn[set_locals memory globals];rewrite Mz,Gz;exact Extent|].
unfold YbXA,YbcJ,Yef,Yauh,Yj,Yo in Post|-*.
cbn[set_locals memory globals];rewrite Mz,Gz;exact Post.
Qed.

Theorem Yc6j(s t:S)parent prec hp0 child:
mapped s ->YG parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->
Yo s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->Ycp s parent prec ->
evaluate(Yc0,s)=(None,t) ->YbcJ s t parent hp0.
Proof.
intros M Fr Gap Ev Ch H Max Al Full Run.
exact(proj2(Ye1d s t parent prec hp0 child M Fr Gap Ev Ch H Max Al Full Run)).
Qed.
End QbTA.

Module Qa9Q.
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
Import Qb9 Q9E Qbpz QY QU Qm5 QZ Qap Qf7 Qm4 QQd QdL QQ QTV QeX QN Qaq Qbev QaxV.
Import QaMW QbX6 Qa05 QbeI QjA Qad Qbf QmP.
Import QbTA Qbiq Qba6 QoU QaR Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ya8I(s t:S)bs tx msg fence first parent:Prop:=
forall b len,YcJ t parent b len ->24<=len ->
YcJ s parent b len \/
(w2n msg+176<=w2n b /\ exists owns,YZ t bs tx msg fence first owns /\owns b len).

Lemma YkJE(s u t:S)bs tx msg fence first parent:
Ya8I s u bs tx msg fence first parent ->
Yb1 u t bs tx msg fence first ->
(forall b len,YcJ t parent b len ->YcJ u parent b len) ->
Ya8I s t bs tx msg fence first parent.
Proof.
intros R P B b len A Size.
destruct(R b len(B b len A)Size)as[Old|(Low & owns & Rt & O)];[now left|].
right;split;[exact Low|exists owns;exact(conj(P owns Rt)O)].
Qed.

Theorem YeJf(u t:S)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yc0,u)=(None,t) ->
Ya8I u t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & _ & MF & FH & _).
destruct(YabK u t hp M Ptr Al Limit Run)as(top & P & A & Span).
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(Yaxx u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Post:Yf5 t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(Yqk u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
(proj1 L)P A Span _ _ D B Keep);refine(YbRb u t None _ _(proj1 M)Run);cbn;auto. }
destruct(Ye1d u t parent previous hp child M Fr Above(proj1(proj1 I))Ch Ptr Limit Al Pk Run)
as(Extent & Del & l & Slot & End & Origin).
intros b len Alloc Size.
destruct Alloc as[Rel|(v & cap & V & Data & Cap & Small & Heap & ->)].
- destruct(Del b len Rel)as[Old|New];[left;now left|right].
exact(Yb8Z u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b len
(proj1 L)Post New Size(proj2(Extent top P b len Rel))).
- rewrite End in V;injection V as <-.
destruct(Origin top P b cap Data Cap Small)as[(D0 & C0)|(New & Fit & _)].
+ left;right;exists l,cap;auto 8.
+ right;exact(Yb8Z u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b(8*cap)
(proj1 L)Post New Size Fit).
Qed.
End Qa9Q.

Module Qbis.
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
Import Qb9 Q9E Qbpz QY QU Qm5 QZ Qap Qf7 Qm4 QQd QdL QQ QTV QeX QN Qaq Qbev QaxV.
Import QaMW QbX6 Qa05 QbeI QjA Qad Qbf QmP.
Import QbTA Qbiq Qba6 QoU QaR Qae.
Import Qa9Q Qbir.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition YaiK(s t:S)parent(hp:word 64)bs tx msg fence first:Prop:=
forall b len,YcJ t parent b len ->YcJ s parent b len \/
(w2n hp<=w2n b /\ (24<=len ->w2n msg+176<=w2n b /\
exists owns,YZ t bs tx msg fence first owns /\owns b len)).

Lemma Yfsh(s t:S)parent hp bs tx msg fence first:
Ybj8 s t parent hp ->Ya8I s t bs tx msg fence first parent ->
YaiK s t parent hp bs tx msg fence first.
Proof.
intros O R b len A.
destruct(classic(YcJ s parent b len))as[Old|New];[now left|right].
split;[destruct(O b len A);tauto|intro Size;destruct(R b len A Size);tauto].
Qed.

Lemma YbT8(s u t:S)parent hp bs tx msg fence first:
YaiK s u parent hp bs tx msg fence first ->
Yb1 u t bs tx msg fence first ->
forall b len,YcJ u parent b len ->
YcJ s parent b len \/
(w2n hp<=w2n b /\ (24<=len ->w2n msg+176<=w2n b /\
exists owns,YZ t bs tx msg fence first owns /\owns b len)).
Proof.
intros O P b len A;destruct(O b len A)as[Old|(Low & R)];[now left|right].
split;[exact Low|intro Size].
destruct(R Size)as(H & owns & Rt & Own);split;[exact H|exists owns;exact(conj(P owns Rt)Own)].
Qed.

Lemma YfZM(s t:S)parent hp bs tx msg fence first:
YaiK s t parent hp bs tx msg fence first ->Ybj8 s t parent hp.
Proof. intros O b len A;destruct(O b len A)as[Old|(Low & _)];auto. Qed.
End Qbis.

Module QcJa.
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




Import QabQ QY Qyl Qah Qa2 QU Qce Qow QuS Qm5 QZ Qap QbV Qbw QaE QJ8 QQ QwA Qqk QJ Qov QmP QN QyE QQ9 QbU QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb9.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Let keys:=strlit "ev"::strlit "cur_cont"::Yxv.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yiaq(s t:S) (parent prev:word 64) (Gap:w2n prev+104<=w2n parent):
YG parent ->mapped s ->(w2n parent)+32<dimword 64 ->Ywl s scratchStart(w2n prev) ->
evaluate(YrJ,s)=(None,t) ->Yb1 s t bs tx msg fence first.
Proof.
intros Fr M End Range Run owns Rt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(Yao7 s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Yiz s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply K;now left.
Qed.
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgR0(s t:S)parent r:
mapped s ->YG parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(YiF,s)=(r,t) ->Yb1 s t bs tx msg fence first.
Proof.
intros M Fe Ev Run owns Rt.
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
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

refine(Yiz s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply HK;lia.
Qed.

End Dispatch.
End QcJa.

Module Qcj5.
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
Import QbYB QbG7 Qbir QbeO Qa5K QbDu Qa4s QY Qyl Qah QU QTm Qce Qcz Qow QuS Qap QbV Qbw QaE QJ8 QQ Qqk QJ Qac QN QcE.
Import Qbis Qb9 QcJa.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfJO(en s last origin:S)result parent prev child empty hp bs tx msg fence first:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcz.finish_body en YdO s ->
YG parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->return_view last parent prev ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=Yji) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yyw)) ->
reached Qcz.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent prev ->YaiK origin v parent hp bs tx msg fence first) ->
YaiK origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch View Account.
assert(Split:exists t r,evaluate(YiG,s)=(r,t) /\
((r=None /\evaluate(YiF,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YiG YiF,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)t last exn(proj1(YP _ _ _ _ Pref M))Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(YbES Qcz.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
assert(Keep:forall q,Yax5 parent prev q ->memory last q=memory v q).
{ intros q Obs;rewrite <-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|reflexivity].
pose proof Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YP _ _ _ _ Run M)as Mt.
refine(YgH YiF t q(proj1 Mt)_(YiF,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Y8O as(Calls & Glob & Checked).
apply(YAI _ _ _ _ _ _(proj1 Mt)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold Yax5,YNj in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
}
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow(YbAS v last parent prev Keep View))as O.
destruct View as(z & l & Pz & Slot & Place & Post).
assert(B:Ybfz v last parent).
{ refine(Ybj6 v last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold Yabs in W;unfold YNj;lia. }
intros b len Alloc.
refine(YbT8 origin v last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(YeA v t last _ _ _ _ _(Ya1 v t _ _ _ _ _ Frame)_).
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|intros owns Rt;exact Rt].
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YgR0 _ _ _ _ _ t last parent _(YP _ _ _ _ Run M)Fr Ev Release).
Qed.
End Qcj5.

Module Qcbp.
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
Import Qakg QY Qyl Qa2 QT7 Qap QahF Qm4 QQ QUq QgR QR5 Qamb QN Qbo Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma Ye09 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
exists hp top,table_heap_frame s t hp top /\
forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Fr Ix Zero Run.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists hp,top;split.
2:{ intros k I;refine(YbD k _(Ybw k 8)Yn7 _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Ypy;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
End Qcbp.

Module Qcj6.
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
Import QY Qd6 QOF QbG7 Q8i Qgb QT QZ Qap QaE QaV Qa0 QQ QdS QdX Qcf QJ QxF Qjt QN Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgIO(s t:S)ev rec l r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
w2n rec+104<=w2n ev ->YkO s ev rec ->YBC t ev rec l ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall p,Yabs ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr Ev(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
Bound(Fit & Side)Bank Width Run Flow p Small.
unfold Yabs in Small.
specialize(Side base cap B Cap);unfold Yh3,Ybh in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- assert(Same:forall i,i=8 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj;apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia)Width Run).
- destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold Ylg;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
specialize(Bank base cap);rewrite !Same in Bank by auto;specialize(Bank B Cap).
apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia)Width Run).
+ unfold Ylg;lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq).
now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ydsj(s t:S)args ev rec l r:
mapped s ->YG ev ->Ya0 s ev rec ->
w2n rec+104<=w2n ev ->YkO s ev rec ->YBC t ev rec l ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall p,Yabs ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Bound Bank Place Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(YgIO en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(YgIO en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body eq_refl).
Qed.
End Qcj6.

Module QcuW.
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
Import QOF QcH Q1H QbG7 QbeO Qcbp QbDu Qcj6 Q8i QadU Qa5v Qas QY Qyl Qa2 Q6d QBk QuS QZ Qap Qf7 Qm4 QaD Qa0 Qbr QQ QYE QwA Qqk Qamb QN QBl Qad QRe.
Import Qa5K Qa4s.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ye0Z(s t:S)p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->
(exists ws item,YaA s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow(z & l & Pz & Slot & Place & Post)Old G.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
destruct(Ye09 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(YdSH s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bu:YkO u ev rec).
{ apply(Yyu s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

assert(PlaceT:YBC t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj z ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold Yax5;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-!K by auto;apply Place. }
assert(High:forall a,Yabs ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YWd 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YWd 1],u)=(r,t))in Push];
exact(Ydsj u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold Yabs in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbD k _(Ybw k 8)(Yyo p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(Ye1h bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp top Before After
(proj1(proj1 Ix))Et _ _ Old(Ybj6 s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High)G).
- destruct Step as[Ptr Hb Al Span BG TG Du Bu0 W].
constructor;[exact Ptr|unfold Yo;rewrite K by(cbn;tauto);exact Hb|exact Al|exact Span|
rewrite K by(cbn;tauto);exact BG|rewrite K by(cbn;tauto);exact TG|congruence|congruence|].
intros a A;rewrite Keep;[now apply W|change(w2n hp<=w2n top<=scratchStart)in Span;lia].
- intros k I;rewrite K;[now apply Saved|destruct I as[<-|I];[now left|right;apply in_or_app;now right]].
Qed.
End QcuW.

Module QbTB.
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
Import QblD QcHg Qbpy Qvg QcZ3 Qb3x Q9E Qas QgW Qcj QU QBk Qm5 Qap Qf7 QaE Qm4 QaD Qpb QQ Qqk QTV QeX QN Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YH<=w2n tx.

Lemma YfXi(s u a c:state 64 F)child parent:
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
mapped u ->Ya u(strlit "child")child ->YG parent ->YD c parent ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->
evaluate(Yht,u)=(None,a) ->evaluate(Ynh,a)=(None,c) ->
Layout a /\Layout c.
Proof.
intros Joint Ch M Name Fr Ac View Cu Roll Account.
injection View as Mem Dom Be.
pose proof(YP _ _ _ _ Roll M)as Ma.
assert(Act:YD a parent).
{ unfold YD;rewrite <-(Y5v a c None _(proj1 Ma)Account);exact Ac. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(Yflx start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y M Name Fc Ru(Ym7 s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YhbL start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
a c parent Ma Act Fr Account Ca)as Cc.
exact(conj Ca Cc).
Qed.

Lemma YfbZ(u c:state 64 F)child parent previous:
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->
Layout u ->evaluate(Yc0,u)=(None,c) ->
Layout c \/Y8s u parent msg.
Proof.
intros M Fr Above Ch Ix Chain Pk Logs Floor(Ready & Safe)Lu Succ.
destruct(classic(Y8s u parent msg))as[Bad|Clear];[now right|left].
pose proof(proj1(proj1 Ix))as A.
refine(YhcN start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
M Fr Above Ch Ix Chain Pk Logs Floor LT _ Succ).
refine(YeO6 start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
intros ws item Placed Loc Prefix b len q k Alloc Seg;apply NNPP;intro Bad;apply Clear.
assert(High:w2n msg+176<=w2n b).
{ destruct Chain as(owns & _ & Del).
destruct Alloc as[D|V];[exact(proj2(Del parent previous(or_introl eq_refl)b len D))|].
destruct V as(l & cap & Slot & Data & Size & Small & Heap & _).
exact(proj1(Ready parent A l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,q,k;refine(conj(proj1 Prefix)(conj Alloc(conj Seg(conj High(conj _ Bad))))).
destruct(Loc q k Seg)as[(_ & End)|OK];[|exact OK].
pose proof Prefix as(_ & _ & _ & hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _).
exfalso;apply Bad;right;lia.
Qed.
End Result.
End QbTB.

Module QcJb.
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
Import QcHf QlV QcH QJf QjB QCE Qvg Qas QgW Qcj QFK QT Qa2 QU QsA Qp7 Qap QaD QQ Qqk Qbf9 QaH QN Qay Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma YgXU(s t:state 64 F)child bound account storage ws item L:
let Rows:=fun x=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yht,s)=(None,t) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Rows s ->YaA t ws item /\Rows t.
Proof.
intros Rows M Ch Fr Access Links Call C R0.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(Entry:YbB en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(YcD s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(Yh5 s en bound child account storage eq_refl Access)as Ra.
assert(R1:Rows en)by exact(YcK s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
split.
2:{ refine(YcK last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(Yd60 en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After R1 Name Fr Ra Links Body). }
apply(Yqb last(set_locals(locals s)last)ws item);try reflexivity.
pose(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YDR en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaQ YI(Yh guestFn_rollback_child_access)en)as(k & Debit).
destruct(YagV en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)
as(_ & Own & Keep & _).
assert(Keys:forall key,FLOOKUP(globals last)key=FLOOKUP(globals en)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ en last _(proj1 M)Body);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(proj1 Entry)as(hp & H & A & Cap & Low & R).
exists hp;split;[unfold Yo;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(Yh4 en last hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).

Qed.
End Storage.
End QcJb.

Module Qc2N.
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
Import Qf3 Q1H QbG7 QbeO QaUz QbDu QcJb QapJ Qvg Qas QgW Qcj QU QBk QatP QZ Qap Qf7 QaE Qm4 QaD QQ QgR Qqk QN Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YH<=w2n tx.

Let Good:=fun s:state 64 F=>Yfj s bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma YkBA(u a c:state 64 F)parent previous:
YG parent ->scratchStart<=w2n previous ->Ycp u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->
mapped a ->YD a parent ->evaluate(Ynh,a)=(None,c) ->
Layout a ->Good a ->Good c.
Proof.
intros Fr Low Full High M A Account(ws & item & L & _ & _ & _ & _ & (Cache & _) & _)Ga.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
assert(K:forall p,YNj parent previous p ->memory c p=memory a p).
{ intros p W;apply(YKC a c parent None(proj1 M)A Account).
intros i I E;unfold YNj in W;apply(f_equal w2n)in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Head:Ybfz a c parent).
{ refine(Ybj6 a c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YNj in W;lia);reflexivity.
- intros p W;apply K;unfold Yabs in W;unfold YNj;lia. }
pose proof Cache as(hp & H & Al & Max & _).
pose proof(Y5v a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(Ye1h bs pl rows n bo arr tx log buf address msg fence first lo a c parent hp hp BL LT A _ _(fun k _=>Keys k)
(ex_intro _ ws(ex_intro _ item Cache))Head Ga).
- unfold YD;rewrite Keys;exact A.
- constructor;[exact H|unfold Yo;rewrite Keys;exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys|apply Keys|exact D|exact B|].
intros p Bound;apply(YKC a c parent None(proj1 M)A Account).
intros i I;apply Ypy;[exact Fr|cbn in I;lia|change(w2n hp<=scratchStart)in Max;lia].
Qed.

Lemma YkTy(u a:state 64 F)child parent previous bound x y:
YG parent ->scratchStart<=w2n previous ->Ycp u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->
mapped u ->Ya u(strlit "child")child ->YG child ->
YeH u bound child x y ->Ybf u child msg ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YD a parent ->evaluate(Yht,u)=(None,a) ->
Layout u ->Good u ->Good a.
Proof.
intros Fr Low Full High M Name Fc Ru Links Iu Aa Roll
(ws & item & L & _ & _ & _ & _ & C & _) ((Logs & Active) & Clear & Capacity).
pose proof(proj1(proj1 Iu))as A.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
assert(Head:Ybfz u a parent).
{ refine(Ybj6 u a u parent previous l Fr Full Slot _ _).
- intros p W;symmetry;apply High;unfold YNj in W;lia.
- intros p W;apply High;unfold Yabs in W;lia. }
destruct Head as(Alloc & Header).
destruct(YgXV u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru Links Roll(proj1(proj1(proj2 Iu))))as(Pres & _).
destruct(YJ1 u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Active parent A))as(R & Rows & Sep).
destruct(YgXU bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y ws item R M Name Fc Ru Links Roll C Rows)as(Cache & RowsA).
assert(Id:forall e,YD a e ->e=parent).
{ intros e Ae;unfold YD in Ae,Aa;rewrite Aa in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae).
- intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs parent A v d c H1 H2 H3 Small Heap)as(Floor & owns & Rt & O).
exact(conj Floor(ex_intro _ owns(conj(Pres owns Rt)O))).
- refine(Y1F a parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R RowsA _).
intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros(w & q & b & len & c & k & Other & Hit & Rest).
destruct(live_cache_unique a ws item w q Cache Other)as(-> & ->).
apply(Clear parent A);exists ws,item,b,len,c,k;exact(conj(proj1 C)(conj(Alloc b len Hit)Rest)).
- intros v d S0 Data Size;destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3).
exact(Capacity parent A v d H1 H2 H3).
Qed.
End Result.
End Qc2N.

Module QcuX.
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
Import Q1H Qc2N Qvg Qas QgW Qcj QY QU QBk Qap Qf7 QaE QbQ Qm4 QaD Qpb QQ Qqk QaH QN Qay QV2 Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YH<=w2n tx.

Let Good:=fun s:state 64 F=>Yfj s bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma YfXk(s u a c:state 64 F)child parent previous:
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
mapped u ->Ya u(strlit "child")child ->YG parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->Yj u parent 216=Word(n2w 0) ->Ycp u parent previous ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->Layout a ->
evaluate(Yht,u)=(None,a) ->evaluate(Ynh,a)=(None,c) ->
Good u ->Good c.
Proof.
intros Joint Ch M Name Fr Low Gap Parent Iu Buf Zero Full View Cu Ca Roll Account Gu.
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_ & _ & Ia & _ & High & _).
injection View as Mem Dom Be.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
refine(YkBA start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a c parent previous Fr Low Full Keep(YP _ _ _ _ Roll M) (proj1(proj1 Ia))Account Ca _).
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YkTy start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child parent previous bound x y Fr Low Full Keep M Name Fc Ru(Ym7 s u child msg Mem Links)
Iu(proj1(proj1 Ia))Roll Cu Gu).
Qed.
End Result.
End QcuX.

Module QdyV.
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
Import QcH Qf3 QaUz Qbpy Qb3x Q9E Qbpz Qas QY Qa2 QU Qm5 QatP QoU Qap Qf7 Qm4 QaD Qj8 QdL QQ QTV QeX Qbf QN Qaq Qar QaxV Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition Yhea {F}(s t:state 64 F)parent:Prop:=
forall hp,Yo s hp ->forall b len,YcJ t parent b len ->
YcJ s parent b len \/w2n hp<=w2n b.

Theorem Ylqv {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first[(parent,previous)] ->Ycp s parent previous ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 s parent fence ->
w2n log+YH<=w2n tx ->
Yc02 start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(Yc0,s)=(None,t) ->
Yhea s t parent ->
packet_live t t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\
~Y8s t parent msg.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After
(ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows & ItemAway & RowAway)E Growth.
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
pose proof(Yaxx s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(YabK s t hp M H A Max E)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbD k _(Ybw k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yat(YcJ s parent)r ->
forall b len a,YV r b len ->YA b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YA in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YS in Clear;lia. }
split.
- refine(Y1F t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r Inner b len q k Hit Seg.
destruct(Growth hp H b len Hit)as[Old|New];[exact(RowAway r Inner b len q k Old Seg)|].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
right;pose proof(proj2(proj2(Ycu s hp _ _ _ _ Rep Base Wide q k Seg)));lia. }
refine(Yd0y s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros a[[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
* apply Early;unfold YA in B;lia.
* apply Early;unfold YA in T;lia.
* apply LK;right;right;now left.
* apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(Ycu s hp _ _ _ _ Rep Base Wide b len S)))).
* apply Early;unfold YA in J;lia.
- intros(w & q & base0 & len0 & c & k & Other & Alloc & Seg0 & _ & _ & Bad).
pose proof Cache as(h & H0 & _ & _ & Low & C0).
assert(h=hp)by(unfold Yo in H,H0;rewrite H in H0;injection H0;auto);subst h.
assert(NewCache:YaA t ws item).
{
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yh4 s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
* pose proof Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
pose proof C0 as(_ & (_ & Slot) & _ & Earlier & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YA in Cell;lia.
* exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(Ykw s hp ws item Low C0 b len(or_intror Seg))))).
}
destruct(live_cache_unique t ws item w q NewCache Other)as(-> & ->).
apply Bad;destruct(Growth hp H base0 len0 Alloc)as[Old|New];[exact(ItemAway base0 len0 c k Old Seg0)|].
right;pose proof(proj2(proj2(Ykw s hp ws item Low C0 c k(or_intror Seg0))));lia.
Qed.
End QdyV.

Module QcJc.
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
Import QbeI Q1H QcHg QdyV QcHW Qvg Qb3x Q9E Qas QU Qm5 Qap Qf7 QaE Qm4 QaD QQ QTV QeX QN Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhec(start u c:S)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(Yc0,u)=(None,c) ->YD c parent ->Good u ->~Good c ->
exists hp,Yo u hp /\~YaUR u c bs tx msg fence first parent hp.
Proof.
intros builder Good BL LT M Fr Above Ch Ix Chain Pk Logs Floor Lu Succ Et Old Lost.
pose proof(proj1(proj1 Ix))as A.
pose proof Old as((Ready & Safe) & Away & Capacity).
pose proof(Away parent A)as Clear.
assert(Layout:Yc02 start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb).
{
refine(YeO6 start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
intros ws item Placed Loc Prefix b len q k Alloc Seg;apply NNPP;intro Bad;apply Clear.
assert(High:w2n msg+176<=w2n b).
{ destruct Chain as(owns & _ & Del).
destruct Alloc as[D|V];[exact(proj2(Del parent previous(or_introl eq_refl)b len D))|].
destruct V as(l & cap & Slot & Data & Size & Small & Heap & _).
exact(proj1(Ready parent A l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,q,k;refine(conj(proj1 Prefix)(conj Alloc(conj Seg(conj High(conj _ Bad))))).
destruct(Loc q k Seg)as[(_ & End)|OK];[|exact OK].
pose proof Prefix as(_ & _ & _ & hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _).
exfalso;apply Bad;right;lia.
}
pose proof Lu as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & hp & _ & _ & _ & (H & _ & _ & _ & _ & _ & MF & FH & _) & _) & _).
exists hp;split;[exact H|].
intros(Del & Vector);apply Lost.
assert(Growth:Yhea u c parent).
{ intros h Ptr b len Alloc.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Alloc as[D|(l & cap & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Vector l b cap S0 Data Size Small)as[(P & B & C)|(New & _)];[left;right;exists l,cap;auto 8|now right]. }
destruct(Ylqv start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
M Fr Above Ch Ix Chain Pk Logs Floor LT Layout Succ Growth)as(Live & Clean).
pose proof(proj1(Yfb2 u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor Succ))as Pres.
assert(Id:forall e,YD c e ->e=parent).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae);[|exact Live|exact Clean|].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A0 & B & C)|(New & _ & Own)].
+ destruct(Ready parent A l data cap A0 B C Small Heap)as(Fit & owns & T & O).
split;[exact Fit|exists owns;exact(conj(Pres owns T)O)].
+ split;[lia|exact Own].
- intros l data Slot Data Tiny.
destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))
as[(A0 & B & C)|(_ & Impossible & _)];[exact(Capacity parent A l data A0 B C)|lia].
Qed.
End QcJc.

Module QcuY.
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
Import QOF QcH Q1H QbG7 QbeO Qcbp QbDu Qcj6 Q8i QadU Qa5v Qas QY Qyl Qa2 Q6d QBk QuS QZ Qap Qf7 Qm4 QaD Qa0 Qbr QQ QYE QwA Qqk Qamb QN QBl Qad QRe.
Import Qa5K Qa4s.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qf3 Q1H QbG7 QbeO QaUz QbDu QcJb QapJ Qvg Qas QgW Qcj QU QBk QatP QZ Qap Qf7 QaE Qm4 QaD QQ QgR Qqk QN Qad.
Import Qbir QoU QbTA Qba6 Qm5 QaxV Qae.
Import alignment.

Lemma YkBz(u a c:S)parent previous:
YG parent ->scratchStart<=w2n previous ->Ycp u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->
mapped a ->YD a parent ->evaluate(Ynh,a)=(None,c) ->
Ybfz u c parent.
Proof.
intros Fr Low Full High M A Account.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
assert(K:forall p,YNj parent previous p ->memory c p=memory a p).
{ intros p W;apply(YKC a c parent None(proj1 M)A Account).
intros i I E;unfold YNj in W;apply(f_equal w2n)in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ybj6 u c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YNj in W;lia);reflexivity.
- intros p W;assert(B:YNj parent previous p)by(unfold Yabs in W;unfold YNj;lia).
rewrite K by exact B;apply High;unfold YNj in B;lia.
Qed.

Theorem Ye0Y(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->Ybfz s t ev.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow(z & l & Pz & Slot & Place & Post).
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
assert(PlaceT:YBC t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj z ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold Yax5;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-!K by auto;apply Place. }
assert(High:forall a,Yabs ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YWd 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YWd 1],u)=(r,t))in Push];
exact(Ydsj u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold Yabs in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ybj6 s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High).
Qed.

Lemma Yhee(s t:S)parent prec hp0 child:
mapped s ->YG parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->
Yo s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->Ycp s parent prec ->
evaluate(Yc0,s)=(None,t) ->Ybj8 s t parent hp0.
Proof.
intros M Fr Gap E Ch H Lim Al Full Run.
destruct(YabK s t hp0 M H Al Lim Run)as(top & P & _).
exact(Yh59 s t parent hp0 top P(Yc6j s t parent prec hp0 child M Fr Gap E Ch H Lim Al Full Run)).
Qed.
End QcuY.

Module QbYC.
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
Import QaKh Qtj QaXU Qpa QcuW Qbnx Qa4s Q8i Q9E QbM QuS Qm5 QcW Qcc QKc QOg QwA QTV Qac Qni QdO Qet.
Import QbTB Qa5v QblD Qbpy.
Import QcuX Qa05.
Import QcJc Qba6 QbTA Qad.
Import Qbnw QcH.
Import Q1H Qc2N Qvg Qas QgW Qcj QY QU QBk Qap Qf7 QaE QbQ Qm4 QaD Qpb QQ Qqk QN QV2 Qcd.
Import Qbir QcuY QoU QjA QeX QaH Qay QbDu.
Import Qbis Qb9 QbTi Qa9Q.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YbTO(u s:S)parent b len:
memory s=memory u ->YcJ u parent b len ->YcJ s parent b len.
Proof. unfold YcJ,Yef,Yj;intros E;now rewrite E. Qed.

Theorem YhvU(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop hp:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->
Yo s hp ->YaiK s v parent hp bs tx msg fence first.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Hp.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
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
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
intros b len Alloc.
pose proof(proj1(Ye0Y c v Yy8 parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_ & _ & Ia & _ & High & _).
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
left;apply(YbTO u s parent b len(eq_sym Mem)).
exact(proj1(YkBz u a c parent previous Fr Low Pu Keep(YP _ _ _ _ Roll Mu)
(proj1(proj1 Ia))Account)b len AtC).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
intros b len Alloc.
pose proof(proj1(Ye0Y c v YtA parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
assert(Hu:Yo u hp)by(unfold Yo;rewrite Keys by(right;now left);exact Hp).
unfold Yo in Ptr,Hu;rewrite Hu in Ptr;injection Ptr as <-.
assert(R:YaiK u c parent hp bs tx msg fence first).
{ apply Yfsh.
- exact(Yhee u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hu Max Al Pu Succ).
- exact(YeJf u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ). }
destruct(Ye00 bs pl rows n bo arr tx log builder msg fence first c v YtA parent previous o
(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow)as(_ & _ & _ & Pass & _).
destruct(YbT8 u c v parent hp bs tx msg fence first R Pass b len AtC)
as[Old|New];[left|now right].
exact(YbTO u s parent b len(eq_sym Mem)Old).
Qed.
End Return.
End QbYC.

Module QbPe.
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
Import QcH QaKh QbOT Q2r Qa05 Qf3 Qtj Qbpy Qada Qafz Q6g QGm Qpa Qbnx QabQ Q8i QadU QTz Qa9K QaAp Q9E QaRc QbM Qas QY QZ Qf7 QaE Qm4 QQ QKc QOg QTV Qac QaS Qni QeX QaR QN QdO Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YfLh(x en mid u:S)child rec parent previous message rest msg:
Yq9 x en child rec parent previous(n2w 2)message rest ->
Yw0 x msg ->YjD x en ->
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory en a) ->
Yl u=Yl(Ye2 mid parent previous) ->
(exists ws item,YaA x ws item /\YaA mid ws item) ->
YD u parent ->Ycp u parent previous ->
~Y8s u parent msg /\YaPc u.
Proof.
intros(Chain & _ & _ & Child & Base & R & Gap & (Floor & Roof & _) & Top & _)
Clear(Keep & _)Deposit Frame(ws & item & Old & New)Active
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _).
enough(Safe:(Y8s u parent msg \/ ~YaPc u) ->False).
{ split;[intro O;apply Safe;now left|apply NNPP;intro N;apply Safe;now right]. }
intros Bad;refine(Clear rec parent _ _).
{ exists child,rec,((parent,previous)::rest);split;[exact Chain|now left]. }
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj u p i=Yj x p i).
{ intros p i H Bound;unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory u=memory mid).
assert(BoundA:w2n previous<=w2n(p+n2w i)%w)
by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Deposit by(first[apply YJ6;[exact Child|right;lia]|lia]).
apply Keep;change(w2n Yy)with scratchStart;lia. }
assert(Slot:Yj x parent 88=panSem.Word l)by(rewrite <-High by lia;exact L).
destruct Bad as[(w & q & b & len & c & j & Live & Alloc & Rest)|Tiny].
- left;pose proof(Yfcr mid mid u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
+ left;refine(YAS x u parent tab b len(eq_trans(eq_sym(High parent 136 ltac:(lia)ltac:(lia)))Tab)_ _ T).
* apply(High parent 136);lia.
* intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+ rewrite L in P;injection P as <-.
right;exists l,z;rewrite <-High by lia;rewrite <-High by lia;rewrite <-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite <-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold YD in Active,Ev;rewrite Active in Ev;injection Ev as <-.
rewrite L in P;injection P as <-;exact Wide.
Qed.

Definition Yckc(head x:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev:Prop:=
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
G x /\Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first /\
YkO x parent prev /\Ycn x bs tx msg fence first[(parent,prev)] /\
Ycp x parent prev /\YHP x parent bs pl rows n bo arr tx log builder msg fence first /\
Yt2 x parent fence /\Yjs x bs tx msg fence first parent /\
~Y8s x parent msg /\YaPc x.

Lemma YelR(start before s mid x:S)head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
YjD before s ->Yw0 before msg ->
(exists ws item,YaA before ws item /\YaA s ws item) ->
(exists ws item,YaA s ws item /\YaA mid ws item) ->
mapped s ->mapped mid ->G mid ->YAu mid child rec bs tx msg ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory s a) ->
YDA s mid bs tx msg fence first ->
(forall low,YaG low(globals s) ->YaG low(globals mid)) ->
Yl x=Yl(Ye2 mid parent prev) ->
YHj s x parent prev bs tx msg fence first ->
Yckc head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev.
Proof.
intros G builder Bx Prot Safe(ws & item & Old & New) (w & q & Now & Post)M Mid Gm(St & Bm & Links & Reads)
Parked Return High LowCells Grow X Ix0.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(YaLo start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(YJ6 child a Fc(or_intror L)))).

pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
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
assert(GrowX:forall low,YaG low(globals s) ->YaG low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ybdm s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX
(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & warm & _ & _ & Lim & _ & _ & FM & MF & FH & _).
change(w2n h<=scratchStart)in Lim.
destruct(Yad8 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own & Fl).
refine(conj Gx(conj Ix(conj Rx(conj Cx(conj Px(conj Own(conj Fl(conj Lx _)))))))).
exact(YfLh before s mid x child rec parent prev message rest msg Target Safe Prot High X
(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px).
Qed.
End QbPe.

Module Qc2O.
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
Import QOF Qam0 QbPe QbG7 Qbir Qa5K QcuY QbDu Qcj6 Qa4s Q8i QadU QabO Q9E Qas QY Qyl QU QBk QTm Qm5 QZ Qap QaE Qm4 QQ Qcf QN Q8r Qai0 Qad QeX QTV Q1H QcO Qtj Qf7.
Import Qbis Qb9 Qa9Q QcHX QbGL Qcat QGw.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yiin(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->Ybfz s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow(v & l & Pz & Slot & Place & Post).
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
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
assert(PlaceT:YBC t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj v ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold Yax5;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-!K by auto;apply Place. }
assert(High:forall a,Yabs ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(Ydsj x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YBC in *;unfold Yj in *;rewrite <-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold Yabs in Small;
rewrite Yq in Eq by lia;lia. }
exact(Ybj6 s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High).
Qed.

Theorem Yijn(head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop hp:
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
return_view v parent previous ->Yo u hp ->YaiK u v parent hp bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok ViewEnd Hhp.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(YP _ _ _ _ Succ Mu)as Mc.
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
unfold Yo in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as <-.
intros b len Alloc.
destruct(creation_result c v parent previous o bs tx msg fence first Mc
Fr(proj1 Ic)Low Gap Bc(YbRx bs pl rows n bo arr tx log builder msg fence first c(proj1(proj1(proj2 Ic))))Tail Ok)
as(((_ & _ & _ & Pass & _) & _) & _).
refine(YbT8 u c v parent hp bs tx msg fence first _ Pass b len _).
- apply Yfsh.
+ exact(Yhee u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
+ exact(YeJf u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ).
- exact(proj1(Yiin c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok ViewEnd)b len Alloc).
Qed.
End Qc2O.

Module Qc2P.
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
Import Qbir Qa4s Qcj5 QbYC QbeO QaDB Qad Qap QTm Qow Qae.
Import Qc2O.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjOS input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yy ->YaiK s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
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
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YbAS last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YbT8 s last z parent hp bs tx msg fence first _(Ya1 last z _ _ _ _ _(eq_sym End))base0 length0(YbTO z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YfJO s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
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
destruct(GrowX(w2n hp)(ex_intro _ hp(conj Hp(conj(N.le_refl _)Cap0))))as(h0 & Ptr & Bound & _).
intros b len Alloc.
destruct(Yijn head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h0
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok V Ptr b len Alloc)as[Old|(New & Safe)];[left|right;split;[lia|exact Safe]].
refine(proj1(Yc0P s x parent prev Fr Px _)b len Old).
intros a W;rewrite MemX;apply Hi;unfold YNj in W;lia.
Qed.
End Qc2P.

Module QcJd.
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
Import QcuY Qa4s QbeO QbG7 Qf7 QbDu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Theorem YiID(s u t pre:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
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
Ycp pre parent previous ->
(forall a,YNj parent previous a ->memory u a=memory pre a) ->
return_view t parent previous ->Ybfz pre t parent.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above Full Prev EndView.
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

pose proof(Ye0Y c t Yy8 parent previous r bs pl rows n bo arr tx log buf msg fence first
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow EndView)as(Alloc & Cells).
assert(H:forall p,YNj parent previous p ->memory c p=memory pre p).
{ intros p Band;rewrite Word,Prev by(unfold YNj in Band|-*;try lia;try exact Band;
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
destruct(Ybj6 pre c pre parent previous l Fr Full Slot
(fun p Band=>eq_sym(H p Band))ltac:(intros p Band;apply H;unfold Yabs in Band;unfold YNj;lia))as(A0 & C0).
split;[intros base0 len I;exact(A0 base0 len(Alloc base0 len I))|].
intros v d cap T1 T2 T3;destruct(Cells v d cap T1 T2 T3)as(E1 & E2 & E3);exact(C0 v d cap E1 E2 E3).
Qed.
End QcJd.

Module Qc2Q.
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
Import Qbir Qa4s Qcj5 QbYC QbeO QaDB Qad Qap QTm Qow Qae.
Import QcJd.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiII(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->YkO s parent prev ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YcsI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yy ->YaiK s z parent hp bs tx msg fence first.
Proof.
intros M Bank(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _ & Pk & _)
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
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YbAS last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YbT8 s last z parent hp bs tx msg fence first _(Ya1 last z _ _ _ _ _(eq_sym End))base0 length0(YbTO z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YfJO s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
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
assert(H:forall a,YNj parent prev a ->memory x a=memory s a).
{ intros a Band;rewrite MemX;apply Hi;unfold YNj in Band;lia. }
intros b len Alloc;left.
exact(proj1(YiID mid x y s child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above Pk H V)b len Alloc).
Qed.
End Qc2Q.

Module QcuZ.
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

Import QbeO Qa5K QuS QZ Qap QbV Qbw QaE QQ QJ QN QQ9 QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfHl {F}(x s t:state 64 F) (ev rec:word 64)r:
mapped x ->YG ev ->YD s ev ->
w2n rec+104<=w2n ev ->Ywl x scratchStart(w2n rec) ->
evaluate(YrJ,x)=(None,s) ->evaluate(YiF,s)=(r,t) ->
forall p,Yax5 ev rec p ->memory t p=memory x p.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YP _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yao7 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }

intros p H;unfold Yax5,YNj in H;rewrite HK by lia;apply K;right;lia.
Qed.
End QcuZ.

Module QdyW.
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
Import QbG7 Qbir QbeO QcuZ QbDu Qa4s Qyl Qah QU Qce Qcz Qow QuS Qm5 Qap QaE QJ8 QQ QwA Qqk QJ QN QyE QQ9 QcE.
Import Qbis Qb9 QcJa.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YjGu(en s last origin:S)result parent prev kind hp bs tx msg fence first:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcz.finish_body en YdO s ->
YG parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->return_view last parent prev ->
(forall p v,(p=Yji \/p=YkE) ->
evaluate(p,s)=(None,v) ->Ywl v scratchStart(w2n prev)) ->
(forall p v o,(p=Yji \/p=YkE) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent prev ->YaiK origin v parent hp bs tx msg fence first) ->
YaiK origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch View Range Account.
assert(Split:exists t r,evaluate(YiG,s)=(r,t) /\
((r=None /\evaluate(YiF,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YiG YiF,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)t last exn(proj1(YP _ _ _ _ Pref M))Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=Yji \/p=YkE) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yji;now split;[left|].
- exists YkE;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p & Which & Arm).
exact(Account p u _ Which Arm Flow View).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
pose proof(YfHl u t last parent prev _(YP _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release)as Keep.
pose proof(Account p u None Which Arm(or_introl eq_refl) (YbAS u last parent prev Keep View))as O.
destruct View as(z & l & Pz & Slot & Place & Post).
assert(B:Ybfz u last parent).
{ refine(Ybj6 u last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold Yabs in W;unfold YNj;lia. }
intros b len Alloc.
refine(YbT8 origin u last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(YeA u t last _ _ _ _ _ _(YgR0 _ _ _ _ _ t last parent _(YP _ _ _ _ Prefix M)Fr Ev Release)).
refine(Yiaq _ _ _ _ _ u t parent prev Gap Fr(YP _ _ _ _ Pick M)_(Range p u Which Arm)Run).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QdyW.

Module Qc2R.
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
Import QaKh Qcj4 QdyW QbYC Qbir Qtj QaXU Qpa Qa4s QTz Qcz QaD QQ QalU QN Qad.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem YjGC(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop hp:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yq9 x en child rec parent prev kind message rest ->YjD x en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped en ->G en ->Y7i bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z parent prev ->Yo en hp ->YaiK en z parent hp bs tx msg fence first.
Proof.
intros G Bx(Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow View Hp.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Vlast:return_view last parent prev).
{ refine(YbAS last z parent prev _ View).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
assert(Orig:YaiK en last parent hp bs tx msg fence first).
{ refine(YjGu en u last en result parent prev kind hp bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch Vlast _ _).
- intros p v Which Arm.
exact(YcQq head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm ViewArm.
exact(YhvU bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
hp Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Hp). }
intros b len Alloc;refine(YbT8 en last z parent hp bs tx msg fence first Orig(Ya1 last z _ _ _ _ _(eq_sym End))b len _);exact(YbTO z last parent b len(f_equal memory End)Alloc).
Qed.
End Return.
End Qc2R.

Module Qcu0.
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
Import QaG2 QcIL QcIM QbO7 QcIO.
Import QGw Qa4p Qr2 QcIN Qtj Qada QeD Qpa QabQ Q8i QTz QdA QY QT Qcz Qan QZ QaE QaD QQ Qa6 Qai QJ QN QG QgS QdZ Qae.
Import Qc2P Qc2Q Qc2R QaKh QaXU Qbir Qa4s Qad.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjPa input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yy ->YaiK s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap.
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
refine(YjOS input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.

Theorem Ye5O input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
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
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yy ->YaiK s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary View hp Hp Cap.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YjGC bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z
child rec parent prev kind message rest result cell dir floor packet stop hp Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow View Hp).
destruct Parked as(J & e & r & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(YjPa input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow View hp Hp Cap).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(YaVa start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(YiII before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail View hp Hp Cap).
exact(YcYc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qcu0.

Module Qcu1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDB Qbir Qpa QTz Qbp QTj QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma YfUt(start x en z:S)child rec parent prev kind message rest bs tx msg fence first hp:
YuN start x bs tx msg fence first ->
Yq9 x en child rec parent prev kind message rest ->YjD x en ->
Yo x hp ->w2n hp<=w2n Yy ->
(forall h,Yo en h ->Ybj8 en z parent h) ->
Ybj8 x z parent hp.
Proof.
intros((_ & X) & _) (Chain & _ & _ & _ & _ & _ & _ & Fr & _) (High & _ & _ & Floor)H Bound Origin.
destruct(X child rec _ Chain)as((l & _ & (_ & Tail & _) & _) & _).
destruct(Floor(w2n hp) (ex_intro _ hp(conj H(conj(N.le_refl _)Bound))))as(h & Ptr & Le & _).
intros b len Alloc;destruct(Origin h Ptr b len Alloc)as[Old|New];[left|right;lia].
refine(Y6a x en parent prev Fr(Tail parent prev(or_introl eq_refl))_ b len Old).
intros p _ W;exact(High p W).
Qed.
End Qcu1.

Module Qcu2.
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

Import QoW Qb3W QbaZ Qr2 QhR Qtj Qpa QabQ QTz QdA QY Qh8 Qfq Qcz Qoc Qdi Qa1 Qbj QaD Qa5 QQ QbS QcO QJ Qac QN QgS.
Import QiR.
Import QaKh Qa4s Qbir QbpP QaGf Q4v QTj Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YjTI(x y:S)hp j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YuN start x bs tx msg fence first ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start y ->
Yek bs tx msg fence first x ->Yq6 x ->Yo x hp ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z p r ->Ybj8 x z p hp) ->Yq6 y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->Yq6 y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
assert(View:return_view z p r).
{ refine(YfwG start y z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h & u & H & Catch & U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yl h));rewrite H;exact(YP _ _ _ _ Call Me). }
exact(YjUa start x en z y child rec p r tail bs tx msg fence first hp
Full(proj1(proj1 Next)) (proj1 Parent)Protection Read Old Heap Small(YP _ _ _ _ Call Me)Suffix
Exit
(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qcu2.

Module Qc2S.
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
Import QbYu Qcu0 Qcu1 Qcu2 QaGf QbaZ Qdi Qbj Qa5 Qae Qad.
Import Qbis Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiLh input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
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
w2n msg+176<=scratchStart ->Yq6 pre ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start post ->
evaluate(YU,dec_clock pre)=(None,post) ->Yal Yap post=true ->
YbM(dec_clock pre)post j ->Yq6 post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(YbGM input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp & o & f & w & Ptr & _ & Cap & _).
refine(YjTI start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YfUt start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(YbY3 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
apply(YfZM en z parent h bs tx msg fence first).
refine(Ye5O input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0 & _ & _ & _ & H0 & _ & Limit & _);unfold Yo in H,H0;rewrite H in H0;injection H0 as <-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qc2S.

Module Qa8B.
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
Import QfP QaB QaPJ Qb2U QEd QaGT Qb2 QcJ QbR Qb0 QY QT Qah QU Qa6A Qa6E Qa31 QbH Qau QR6 Qan QZ Qaj Qa2T QaN Qba Qa9u QboS QbbR QbGh Qa1N QacC Qbk Qbi Qapx Qaq4 Qbc3 Qdj QboR QbY QaZ Qbz QkY Qbc2 QbaH QQ Qab Qai QdB Qahh QaY Qaf QaVV Qav2 QJ QaS Qa33 QiO QN QbyO QboT Qb18 QboU QbtC Qbv0 Qbv1 Qih QG Qad QayH Qgq Qav Q6N Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition YZz {F}(start:state 64 F)(si:word 64):=
exists d hp,reached QG.entry_call start Ygc d /\Yo d hp /\w2n hp<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
exists si pl fin key b,YZz start si /\reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Yal2(memory b)pl /\Y7B b pl fin /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split.
{ exists d,base;split;[exact At|split;[exact Hp|lia]]. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcUG input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YbmH(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.

Qed.

Local Lemma initialized_setup_key_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl(fin bs:word 64),YZz start si /\Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n YF<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\YaG(w2n fin)(globals u) /\Yal2(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YcBf z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YbmH(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.

Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->
reached QG.entry_call start goal t ->Ya t(strlit "si")si ->
exists b,reached QG.entry_call start base b /\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(Ye9 _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite <- (Yre _ _ _ _ _ _ _ U Frame(YN _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem YlHk input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YnQ s ->Ya s(strlit "si")si ->YZz start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st & Reach & Route).
destruct(YaOH input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(YaBw st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yzu t ->Ya t(strlit "si")si ->YZz start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(Ye9 _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=Yi)by exact(YN _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
rewrite(Yre _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yam5 _ _ _ _ _ Alloc);reflexivity. }

unfold Ya in S;rewrite SiT in S.
destruct(Ye9 _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(YK1,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbI _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(YlHk input ctxt s0 k v si D At S).
Qed.
Theorem YjYb input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YF<=w2n pl /\YZz start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached Yjd en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YdAB input ctxt s0 k en lower D U P ltac:(pose proof(YaH _ _ _ _ Path);lia)Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _).
destruct(ProofBatch0075.Qa9u.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(Ye9 _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhm _ _ _ V)as(w & ->);destruct(YJV en(strlit "si")0 w V)as(ptr & B & W);unfold Ya in B;rewrite Si in B;injection B as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
split;[lia|].
destruct Digit as(d & hp & AtD & Hp & Le);exists d,hp;split;[exact AtD|split;[exact Hp|lia]].
Qed.
Local Opaque evaluate Yi guestAst.

Theorem YbCL input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YF<=w2n pl /\YZz start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(Ye9 _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(YLz _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YjYb input ctxt s0 k lower out pl D U P Visit).
- pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia.
- unfold Ya in *;rewrite <-Keep;exact Pl.
Qed.
End Qa8B.

Module QcJe.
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
Import QaVl Q5W QbjP QY QT Qah Qa2 Qb8 QLk QcK QcW QZ QbF Qap Qcc QaE QR8 QsY Qj8 QQ QbS QgB QoL Qab Qac Qag QiX Qj4 QN Qj3 QPe Qaw QcIi.
Import QbM Qew.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts")then Yar7 else YgW.
Local Example stable_keys:forallb(fun key=>forallb(Qah.entry_ok key(allowed key))(functions guestAst) &&
keeps_key key(allowed key)Ybm)stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yggq(s t:S)r:
mapped s ->evaluate(Ybm,s)=(r,t) ->
forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yao _ _ Closed(Ybm,s)(proj1 M)Checked _ _ Run).
Qed.
End QcJe.

Module Qcu3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j QvN QaGY Qvg Q8y Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qni QiU QN Qay Qae.
Import Qtj Qpa QbM.
Import QnJ QawP QcYk.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeEa(s u:S)op bs pl rows n bo arr tx log builder msg fence first:
let Q:=Ys1 bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t) ->
Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(Y1Q bs pl rows n bo arr tx log builder msg fence first t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
pose proof(Y1Q bs pl rows n bo arr tx log builder msg fence first t z Fin
(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))as(Ix & Warm).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
split;[|exact(YlJK s z u exn bs pl rows n bo arr tx log builder msg fence first Mz Warm Handler)].
destruct Warm as(ev & rec & a & b & Fr & Lo & Gap & St & _).
refine(proj1(YezT s z u exn bs pl rows n bo arr tx log builder msg fence first Mz(conj Ix _)Handler)).
exists ev,rec;auto.
Qed.
End Qcu3.

Module QcJf.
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
Import list.
Import extra.
Import Parameters.
Import QbP Qb2U Qlb Qs0 Qah Qax QbjG QacC Qbi QQ Qao QJ QaS Q6C QiO QN QG Qjv Qpj Qaw.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)YC8=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YiDU {F}(s t u:state 64 F)p:
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
reached YC8 t p u ->YO1 p=true ->
exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaG(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(Ydua s t M A Run)as(key & hp & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;split.
- rewrite(proj2(Yam _ _(YFC header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(Ym0 YC8 t(w2n key+96)Ct _ YO1(proj2 input_key_marks)Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma Yjfi {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YO1 YZF a && arena_check Yye a)xs=true ->
mapped e ->Y7 e ->YO1 p=true ->reached(YOi xs)e p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaG(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YaWe YO7 YC8 e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
exact(YiDU e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YaWe a(YOi rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
exact(IH mid Rest(YP _ _ _ _ Run M)(YvL Yye YHz _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem Yje5 {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YO1 p=true ->reached QG.entry_call start p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaG(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf2(YOi Y5M))en p u)in Tail.
destruct(YaWe Yf2 _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
exact(Yjfi Y5M mid u p ltac:(vm_compute;reflexivity)(YP _ _ _ _ Mem M)(Yyi en mid M Base Mem)Mark Rest).
Qed.
End QcJf.

Module QcJg.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb2U QoM Qlb QT Qah QaSv Qax Qan Qcu QbO QiB QbGu QQ QfC Qf1 QpR QaY Qaf Qao QJ QaS Qjr QN Qjv Qpj Qfa Qad.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.

Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 YC9).
Local Definition from_ripe:=snd(split_sequence 6 YC9).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(YaE YO1 YN5)(functions guestAst)=true /\
init_spine YO1 YN5 6 YC9=true /\
init_spine YO1 YN5 2 from_ripe=true /\
forallb(YaE ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YUK=true /\
excludes_site YlV Yl9 after_blake=true /\
YjK[]after_blake=true /\YhO after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 YoD)) &&
(snd gc<=?w2n YF))YUK=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem Yjor {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)YUK ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
YO1 p=true ->reached YoD s p u ->
exists hp,Yo u hp /\YFO u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YaWe Yf2 _ s u p(proj1 M)eq_refl Mark Path)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M)as Ma.
destruct(YaWe Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YaWe YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YP _ _ _ _ Sponge Mb))as Cc.
destruct(YahO _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YaEp 6 YC9 c d Before)as ToD.
pose proof(YN _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:YaG(w2n YF)(globals d)).
{ refine(Ym0 YC9 c(w2n YF)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)YUK ->In(key,span)statT).
{ unfold YUK,statT;cbn[In];tauto. }
assert(Initial:YFO d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 YoD),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yao _ _(YFC _ _(Members _ _ I)) (fst(split_sequence 9 YoD),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(YahO _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq Yc6O(Seq YcI2 panLang.Skip),d)=(None,e))in Both.
destruct(Ya3 _ _ _ _ Both)as(mid & R & Rest).
destruct(Ya3 _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(YdCP d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(YN from_ripe d CodeD _ _(YaEp 2 from_ripe d last Both))as Ce.
assert(End:YaG(w2n he)(globals u)).
{ refine(Ym0 after_blake last(w2n he)Ce _ YO1
(proj2 input_key_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaT _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yam _ _(YFC _ _(Members _ _ I))after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.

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
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qig Qca0 QkY QT Qah Qny QaSv Qau Qaj QbjG Qba Qbi QiM Qnp Qa0 QbY QbGu QcS QQ Qab Qaf Qvn QJ Qfj QbG QbB QN QG Qpj Qc0 Qad Qam Qav Qben.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yjdd input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc u ->
exists hp,Yo u hp /\YFO u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yad _ _ _ D).

destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YUK ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YUK in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybqb key(n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(Yjor entry u Ygc M Base Zero eq_refl Tail)as(q & Hq & Room).

exists q;auto.
Qed.
End QcJg.

Module QcJh.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qak QbD QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QeA.
Import QbB.
Import QQ Qaw QbP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qak QbD QU.
Import QhG QaU QfD Qc2 QaM.
Import QbB.
Import QaP.
Import Qbz Qax Qdb Qdy QaZ Qbi.

Import QKt Qb2U QkY.
Definition sys_bad:=[strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaE YO1 sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],panLang.Call(Some(_,Some(_,(_,q))))f _=>YO1 p &&sys_allowed f &&excludes_site YO1 sys_allowed q
|seq_first::r,Seq a b=>negb(YO1 p) &&excludes_site YO1 sys_allowed b &&rel_check r a
|seq_second::r,Seq a b=>negb(YO1 p) &&excludes_site YO1 sys_allowed a &&rel_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(YO1 p) &&rel_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(YO1 p) &&sys_allowed f &&rel_check r b
|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YO1 q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match type of Chk with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate Chk end.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(Ye5 _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;
apply negb_true_iff in Chk;congruence. }
pose proof(Ye5 _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end;
inversion Step;subst;
try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=List.app(spine_route(fun p=>match p with Seq a _=>YO1 a|_=>false end)(Yh guestFn_main)) [seq_first].
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_main)=true /\ route_distinct sys_route_edges(Yh guestFn_main)=true /\YO1 Ygc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem Yjfb {F}(sys w1 w2:state 64 F):code sys=Yi ->
reached(Yh guestFn_main)sys Ygc w1 ->
reached(Yh guestFn_main)sys Ygc w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk & Dst & Mk).
exact(YdvZ _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.

Lemma YgbC {F}(s t:state 64 F):code s=Yi ->
reached QG.entry_call s Ygc t ->
reached(Yh guestFn_main)(set_locals FEMPTY(dec_clock s))Ygc t.
Proof.
intros M Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite M,entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
exact Tail.
Qed.
End QcJh.

Module Qcj7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qig Qca0 Qcuz QT Qah Qny QaSv Qau Qaj QbjG Qba Qbi QiM Qnp Qa0 QbY QbGu QcS QQ Qab Qaf Qvn QJ Qfj QbG QbB QN QG Qpj Qc0 Qad Qam Qav Qben.
Import Qdq QcJf QcJg Qa8B QcJh Qa31 QbCj QkY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example input_globals:
root_keeps Ygc=true /\root_keeps Yns=true /\
keeps_key Yg3(sallow Yg3)Ygc=true /\keeps_key Yg3(sallow Yg3)Yns=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YgCe input ctxt s0 k st pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->
YZz start pl ->
exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl /\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl /\YFO st(w2n pl).
Proof.
intros D start Site(d0 & hp & Entry & Ptr & Bound).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad guestAst _ s0 D)as Base.
pose proof(YgbC _ _(proj1 M)Entry)as Main.
destruct(Ya5 _ _ _ _ Site)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(YaIp HostMemory _ start _ st _ M Path Tail eq_refl)as(d & c & At & Run & Suffix).
pose proof(YgbC _ _(proj1 M)At)as Main2.
pose proof(Yjfb _ _ _(proj1 M:code(set_locals FEMPTY(dec_clock start))=Yi)Main Main2)as ->.
destruct(Ybs4 start d Ygc M Base(YGk _ _ D)eq_refl At)as(dg & _ & GD & base & H & DigitBound & _).
destruct(Yje5 start d Ygc M Base eq_refl At)as(hdr & GH & base2 & H2 & Bound2 & _).
destruct(Yjdd input ctxt s0 k d D At)as(base3 & H3 & Rooms).
unfold Yo in Ptr,H3;rewrite Ptr in H,H2,H3;injection H as <-;injection H2 as <-;injection H3 as <-.
destruct input_globals as(G1 & G2 & D1 & D2).
pose proof(YN _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals d)key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yam _ _(YFC _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
exact(Yao _ _(YFC _ _ Member)(Ygc,d)CodeD(G1 _ Member)_ _ Run). }
exists dg,hdr;refine(conj _(conj(N.le_trans _ _ _ DigitBound Bound)(conj _(conj(N.le_trans _ _ _ Bound2 Bound)_)))).
- rewrite(proj2(Yam _ _ YaLV _ _ _ _ Cc D2 Suffix)).
rewrite(Yao _ _ YaLV(Ygc,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
exact(N.le_trans _ _ _(Rooms key span value I G)Bound).
Qed.
End Qcj7.

Module Qc2T.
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
Import Qig Qcj7 Qa8B Qa6U QbOg QbXF QbGq QT QbJN Qah Qny QaSv Qan Qap Qbw QaU QaE QbjG QHp Qa6T Qbk Qnp QbOf QbOe QbOk Qb26 QbOh QbXG QbOj Qb9T QbCY Qbdo Qhn QY0 QDm Qh7 QbOd Qbga Qaf Qao QJ Qb27 QbOi QGH QHJ Qaa QN QaJO QG Qpj Qad QbU QpA.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name: List.In name Ybbf ->
name=Ybgx \/ List.In name Ya2t \/ name=YWh \/ name=YU3 \/ name=pR \/ name=mR.
Proof.
unfold Ybbf,Ybgx,Ya2t,YWh,YU3,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

 
Theorem Yj68 input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(Yh f)s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached(Yh f)s(Yh guestFn_frame_start)head ->
YD head child -> YG child ->
w2n YF<=w2n bs ->YZz start bs ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->Ybwc head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qa6T.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:Ye0 Yd6 ProofBatch0085.Qa6T.Ybr4 ProofBatch0085.Qa6T.YbnX(Yh f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(Yc9 Yd6 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YgCe input ctxt s0 k st bs D InitAt Name)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YFO head(w2n a)).
{ refine(YbtH _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yc17 head hp a(YN _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YD entry child)by(unfold YD;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:YFO handler(w2n a))by(unfold YFO;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YKP p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(Ybgf input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qhn.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybwa entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(Ybi7 input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(YbtI head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:YCV entry h x pad)by(unfold YCV;rewrite G;exact RG).
assert(B:Qhn.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybv9 entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeI(Qhn.bodyof b2R)handler a).
{ refine(Ybn5 entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Ybnh name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YF<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ YaLV _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YbtD YaWA kzg_in entry actual als art child a(proj1 kzg_check)YbtC M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yboc entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Ybvx entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(Ya5h input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(Ybxh entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YbvL entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(Ya5d input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yam _ _(YFC _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YbuK entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold Ykl;lia. }
assert(Full:YeI(Qhn.bodyof name)handler a).
{ refine(Ybph entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qc2T.

Module QcJi.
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
Import Qig QaG0 Qc2T Qa8B QY QT Qah Qan QZ Qgx Qaj QbK QQ Qab Qbga Qaf QJ QbA Qaa QN QG Qj3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgB9 input ctxt s0 k op h en t ev rec tail root stack ws hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0) (Yh(Yaz op))h ->
(op=244 \/op=250) ->
reached(Yh(Yaz op))h Ybm en ->
YaTV en t ev rec tail root stack ->
YZz(set_clock k s0)ws ->w2n YF<=w2n ws ->
Yo en hp ->w2n hp<=scratchStart ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry & last & child & cr & cm & out & At & Run & Back & Active & Cur &
Fr & Lo & Gap & _ & _ & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low)
World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(Yn _ _ _ _ _ _ Path At)as Reach.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeD input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).

assert(Hp:Yo entry hp)by(unfold Yo;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(Yj68 input ctxt s0 k(Yaz op)h entry child ws hp a
D Site Kind Reach Active Fr Front World Hp Hi Above Below)as Keep.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(Yb7w entry last child cr out a(path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcJi.

Module QdyX.
Import QlO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Import Qao.
Import QZd QcL Qai Qaw Qbpr Qcf QdX QaE QbK QbF Qap QZ Qac QlK Qah QmT QcO QaQ Qau Qaa QY.
Import QmS QMG Qbrn Qqp QKo QkT QcK QbA Qam.
Local Opaque evaluate Yi guestAst.
Import QsB.
Theorem YjdL input ctxt s0 k head last child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->
mapped head -> Ya0 head child rec -> YG child -> w2n rec+104<=w2n child ->
YiL head(Y8(memory head)child 112) ->
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
forall off,off=168 \/off=176 ->Yj last child off=Yj head child off.
Proof.
intros D Root M(Ev & Cur & Em & Placed)Fr Gap Quiet Run off Off.
destruct(Yexd child rec off Fr Gap Off)as(Away & High).
set(a:=(child+n2w off)%w)in *.
refine(proj2(YYN head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
set(msg:=QbA.Y8(memory head)child 112)in *.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(QcK.Ybo head child 112). }
assert(Q:YiL en msg)by(change(YiL(Yl en)msg);now rewrite Frame).
refine(YdAS input ctxt s0 k en child msg a r t D
(Yn _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
* exact(N.le_trans _ _ _(proj1 Fr)High).
* right;exists off;auto.
Qed.
End QdyX.

Module QdyY.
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
Import QaA QnJ QgW Qcj QY Qkw QcK QZ QFn QdyX Qb9R QdN Qnq QQ Qgf Qab Qbq QoB Qcf QJ QtZ QbA Qaa QpP Qbf QbR7 QN Qar QG Qj3 Qad QeE Qcd Qaw Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import lemmas.
Local Opaque evaluate Yi guestAst.

Theorem YkmU input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b hp top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
mapped s ->YlW s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall q,w2n bs<=w2n q ->w2n q+8<=w2n hp ->memory t q=memory s q) ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Ev Arenas Ar Geo G Run M Q Ix Hp Pt Al Span Bs Ts Keep.
destruct(YiVB input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b D Site Ev Arenas Ar Geo G Run)
as(head & last & out & child & cr & Reach & Fr & Sep & Low & Gap & (St & _ & (hx & A & B & _) & _) & Body & End & _ & AtStart).
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
pose proof(YdAT input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as New.
pose proof(YjdL input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as Slots.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(YbgZ s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)|].
exists child,cr,a,b;refine(conj Fr(conj Low(conj Gap(conj(YhF last t child cr End New)_)))).
destruct G as(Tables & (floor & Rows) & Links).
pose proof Rows as(A0 & B0 & _).
assert(Handles:forall i,i=168 \/i=176 ->Yj t child i=Yj s ev i).
{ intros i I;unfold Yj at 1;rewrite(f_equal fst End:memory t=memory last).
fold(Yj last child i);rewrite Slots by exact I;rewrite !Ybo.
destruct I as[->| ->];[now rewrite <-A,<-A0|now rewrite <-B,<-B0]. }
split;[exact(proj1(proj1(YbgZ s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)))|].
assert(Le:w2n hp<=w2n child).
{ destruct Fr as(Lo & _);change(w2n Yy)with scratchStart in Span;lia. }
clear A B.
rename Tables into G,Rows into R,Links into L.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(h & H & Al0 & Lim & R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(Yb9V s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & Fence & Top & First & _).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Ykg bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,YaM s hp r ->Yat owns r ->YaM t hp r).
{ intros r Row Apart;apply(Yed s t hp r Row Dom Byte);intros base len addr Seg(Start & End0).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(Yat9 s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)child i=Y8(memory s)ev i)by(intros i I;unfold Y8;f_equal;exact(Handles i I)).
assert(Msg:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split.
- exists hp;unfold YeH;rewrite !C by auto.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj
(Y55 s hp a child(proj1 Ra)Le)
(Y55 s hp b child(proj1 Rb)Le))))))))).
- unfold Ybf in *;rewrite !C,!Msg by auto;exact L.
Qed.
End QdyY.

Module QcJj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbTy QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QauI Qas QY QT Qkb QXl QGP Qb8 Qap QbV QbQ QaD QhE Qbr QpV QdN Qkl QQ QeV Qgf Qab Qao QJ Qac Qag QkZ QN QG Qy8 Qam QKi Qact Qaw Qa7.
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

Lemma Ykop start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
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
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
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
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(YcdF start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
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
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(YWA start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YcnF start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QcJj.

Module QbYD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWp QSD Qbgk QcJj QcuU QKJ Qvg Qas QT Qb8 Qan Qap QbQ Qaj QaD Qbr Qkl QQ Qa6 Qai QJ Qac QkZ Qaa QN QG Qaz Qaw.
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

Lemma Yb7x input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ya7H s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(Ykop s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre f0 r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(YeX2 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End QbYD.

Module QbTC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QvN QPW Qvg Qas QaD QN QBl.
Import Qtj QaEJ Qni QbM QQ.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.

Import panLang.

Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma YbNJ(head s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->refund_path s t ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
G t.
Proof.
intros G M Gs Path StKey.
assert(Frame:memaddrs t=memaddrs s /\be t=be s /\
forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ clear M Gs StKey.
induction Path as[x y(Gl & D & B & _)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Ysx stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D & T & K);destruct J as(E & V & L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)). }
destruct Frame as(D & B & Keys).
exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t
M D B Keys StKey(YaJZ s t Path)Gs).
Qed.
End Transport.
End QbTC.

Module QbTD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QvN QPW Qvg Qas QN QBl.
Import Qtj QaEJ Qni QbM QQ.
Import QbDp Qpa QdL QaG Qae Qad Qafz QWp QbTv QnJ Qap QSD QlT Qcj QY QaD Qcf Qpb.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.

Import panLang.

Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma Yc4W(s t:S):
refund_path s t ->memaddrs t=memaddrs s /\be t=be s /\
forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Path.
induction Path as[x y(Gl & D & B & _)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Ysx stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D & T & K);destruct J as(E & V & L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)).
Qed.



End Transport.

Import HostMemory.

Lemma Yb5G(origin pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
YeQ origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first pre.
Proof.
intros Fr Low Gap(((_ & (St & _) & _) & (_ & aa & ak & Linked) & (Ix & _) & _) & Buf & _).
split;[exact Ix|split].
- exists ev,rec,aa,ak;exact(conj Fr(conj Low(conj Gap(conj St Linked)))).
- exists ev,rec;exact(conj Fr(conj Gap(conj St Buf))).
Qed.
End QbTD.

Module Qcj8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLW Qel QhE QZ Qap Qb8 Qk5 QY.
Import Parameters.
Import QbTD QaEf QDj QWz QWp QSD QdN QnJ QaEJ Qni Qas QdO.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YdRh(s t:S)ev rec i(bs tx msg fence first:word 64):
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
(i=168 \/i=176) ->Yrj s t ev ->
Yj t ev i=Yj s ev i /\Yaw t ev rec /\QPW.refund_path s t.
Proof.
intros Fr Gap Live I Tail.
pose proof Fr as(_ & Roof & _).
set(a:=(ev+n2w i)%w).
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Clr:Yel ev rec a).
{ split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[apply Ne;lia|lia]|split;[lia|split;apply Ne;lia]]. }
assert(Cell:cellP s ev rec a(memory s a)).
{ split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia. }
destruct(Tail s bs tx msg fence first rec a Fr Gap Clr
ltac:(intros j J;apply Ne;unfold Yjf in J;cbn in J;lia)
(conj(fun owns R=>ex_intro _ owns(conj R(fun _ _ H=>H)))Cell))as((_ & St & _ & Same) & Path).
exact(conj Same(conj St Path)).
Qed.

Lemma YdRi(origin pre t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
YeQ origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->
Yrj pre t ev ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first t.
Proof.
intros Fr Low Gap(((_ & St & _) & (_ & aa & ak & Linked) & Tables & _) & Buf & _)Tail.
pose proof(YdRh pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A & New & Path).
pose proof(proj1(YdRh pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(Yc4W pre t Path)as(D & Byte & K).
pose proof(YaJZ pre t Path)as Keep.
assert(Keys:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(proj1(YwU bs pl rows n bo arr tx log buf msg fence first pre t Tables Keys D Byte Keep)).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(Yx2 pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End Qcj8.

Module QdyZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QXH QaeS QWp QSD QbYD QKJ QaEJ QaEf Qbcd Qvg Q8y Qa4m Qas QT Qfq Qb8 Qan Qap QaE QbQ QCD QWz QaD QbK QaV Q4k Qbr Qkl QaM QQ QbZ QjR Qa6 Qab Qai QcO QoB QJ QaW Qac Qag QkZ Qaa QN QG Qaz Qj3 Qaw Qa7.
Import Qtj QbTC Qpa QbM Qew Qah.
Import QnJ Qcj8.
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

Lemma Ykm6 input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Qr:=Ys1 bs pl rows n bo arr tx log builder msg fence first in
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Qr mid) ->
Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(Yb7x s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Yrj pre t ev ->Qr t).
{ intros pre L Tail;exact(YdRi s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaN _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Y1Q bs pl rows n bo arr tx log builder msg fence first mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre LiveP(YaY2 h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.

destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Ybar h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End QdyZ.

Module Qdy0.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import alignment.
Import Parameters.
Import QaG0 QaVl QauF QcJe Qcu3 QXH QaSC QaDT QbpA Q5W Qa8B QcJi QblF Qbgj QdyY QdyZ QnJ Q4v QaIP QUK QbzH Qvg QaMZ Qas QY QT Qb8 Qan QaK Qbg Qcc QaE Qgx QuH QaD Qpb QdN QyH QQ QaQ Qbp Qab Qkv Qai QJ QaW Qac Qaa QN QG Qaz Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YkmY op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YF<=w2n pl ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
w2n pl+64<=w2n bs ->YZz start pl ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (_ & Marks & _)
Layout SP(stop & Hstop & Al & Lim)PL Input.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEa s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(Ykm6 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value & Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YaYW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YaYX s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YaYx s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L))h(Yaz op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data))
(Y4I s pre ev rec tail root stack Chain N Up)))). }
pose proof(YaTW en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Yggq en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:Yo en top)by(unfold Yo;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ybo6 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YgB9 input ctxt s0 k op h en mid ev rec tail root stack pl top
D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
refine(YkmU input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b top stop
D Here(proj1(proj1 St))Aen _(conj Fr(conj Sep _))
(Yoe pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch Men Args
(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte)He Hz Al(conj Growth Lim)
(Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))_).
- destruct Aen as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top0 & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))).
- intros word0 I0;inversion I0.
- intros word0 A0 B2;rewrite <-(f_equal fst Data:memory pre=memory en);apply Keep;lia.
Qed.
End Qdy0.

Module QcJk.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm QhC QTX Qb9 Qamx Qcjv QNR Qht QeH QY QT Qah Qau Qc5 Qap Qbg QaU QaE Qaj Qba Qnl QaD Qzu Qb4 Qbk QaV QQ QbZ Qa6 Qab Qai Qbq Qc8 Qd7 QdW QB0 Qaf Qao Qs2 QJ Qcn Qaa QN QdY QG Qaz Qby.
Import Qas Qcji QazL Qvg.
Import Qan QbYt QcjQ Qtj Q1H Qaht QdZ.
Import Qpa.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem Yffk head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->
storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Yb4 en bs tx anchor fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx anchor fence first recipient) ->
YD origin parent ->Yfj origin bs pl rows n bo arr tx log buf address anchor fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop en ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Ybq head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop t /\ Yqj(set_locals ls(dec_clock s))t bs tx anchor.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Parent Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(Yn _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & jstop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.QTX.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuU en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb1 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Yb4 en block tx anchor fence first key ->
YcL block key \/Yb4 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yb2 en m _ _ _ _ _ _ Preserve K)]. }

refine(Yhjn head cell dir floor packet stop parent input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient
D Sys(Yn _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)
Parent Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB _ _).
- apply(Y5P origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
- refine(YuC head block pl rows n bo arr tx j buf cell dir anchor fence first floor packet stop en m
Me Dom(reached_byte_order _ _ _ _ Visit)_ _ _ Ge).
+ intros;now rewrite G.
+ now rewrite G.
+ intros a _;exact(f_equal(fun d=>fst d a)Same).
- intros u last rv key Seen Su Ready Gu A Read Commit.
destruct(Y5n origin block pl rows n bo arr tx j buf address anchor fence first lo start parent kb Layout Packet Parent)
as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior & (rn & State) & Fl) & _).
refine(Ydc7 input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop anchor fence first address key rv
D M(Yn _ _ _ _ _ _ At Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Commit).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
End QcJk.

Module Qc2U.
Import Qcs Qdj.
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
Import QIQ QE0 QRE QMx QR1 Qb9 Qamx Qcjw QY QT Qap QaE Qaj QaV QQ Qab Qai QdW Qao QJ Qcn Qac Qag Qov Qaa QN QdY QG Qj3.
Import QbYo Qvg Qaht Qas.
Import QcJk Qan Qtj Q1H QdZ QaD.
Import Qpa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma Ygz1 head cell dir floor packet stop parent sys input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->
Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YWx pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
YD origin parent ->Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop p ->
forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\ Yqj(set_locals ls(dec_clock s))t bs tx msg.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybji pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(Yffk head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main(Yn _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YD;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgF entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qc2U.

Module QbPf.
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
Import QIQ QbDp Qa08 QMx Qazm Qas Qnq QdL Qag QN QdY Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Definition Ybh8(x:S):Prop:=Ready x /\YI3 x bs tx msg.

Lemma YdKT(x y:S)hp stop:
Ybh8 x ->Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->
FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->
memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ybh8 y.
Proof.
intros(Init & Reads)H P Al Span BG TG D B Keep.
split;[exact(YgzQ pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init H P Al Span BG TG D B Keep)|].
destruct(proj1(proj1 Init))as(h & old & fresh & warm & L).
pose proof(proj1 L)as Eq;unfold Yo in H,Eq;rewrite H in Eq;injection Eq as <-.
refine(proj1(Yb2p x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P(proj1 Span)D B _ Reads)).
intros a I;apply Keep;[exact(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)].
Qed.
Lemma Yc09(x y:S):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ybh8 x ->Ybh8 y.
Proof.
intros E D B R.
destruct(proj1(proj1(proj1 R)))as(h & old & fresh & warm & P & Al & Lim & _).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(YdKT x y h h R P _ Al(conj(N.le_refl _)Lim)_ _ D B _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
End Prologue.
End QbPf.

Module Qdy1.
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
Import QIQ QaFT QaCL QaYU QbPf Qas QcA QT Qah Qa2 Qcr Qau Qc5 Qj7 QZ Qap QaE Qaj Qcu QfE QQ Qab QhN Qc8 Qth QQN QdW Qaf Qao QJ Qbv Qaa QN QdY QG QlK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(Ybh8 pre bs pl rows n bo arr tx log builder msg fence first).

Lemma Yj2Y input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
sourceBase<=w2n bs ->
forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(YWn x y(strlit "run_precompile")args YgL ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop & End & Span).
assert(Range:Yf4 en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yad _ _ _ D)as Base.
assert(Pure:YhO YgL=true)by(vm_compute;reflexivity).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(YgL,en)Hit Pure _ _ Run(YZo r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YdKT pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yao _ _(proj1 block_pointer_after_init)(YgL,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao _ _(proj1 message_transaction_pointer)(YgL,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(YcuV input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
Lemma Yj25 input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YdKT pre bs pl rows n bo arr tx log builder msg fence first x y hp top Init Ptr Stop Align Span _ _ Dom Byte _).
- exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a _ Low.
refine(YXr input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End Qdy1.

Module Qc2V.
Import QaNs.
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
Import QIQ QMx QbPf Qdy1 Qpa Qas QeL QT Qah Qcr Qc5 Qj7 Qap Qko QaE Qaj QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ QXv Qaa QN QdY QG QlK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(Ybh8 pre bs pl rows n bo arr tx log builder msg fence first).

Lemma YgAs input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child ->YG child ->scratchStart<=w2n floor ->YgE p child floor ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
sourceBase<=w2n bs ->Ready p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->YwT pre bs pl rows n bo arr tx log builder msg fence first t /\ Yqj(set_locals ls(dec_clock s))t bs tx msg) ->
Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Low Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YbMx as Check.
refine(YtX prologue p Ready(Yc09 pre bs pl rows n bo arr tx log builder msg fence first)YFt _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y1u f Name)as[->|[->| ->]].
- intros x b ls rt v y At Prev Enter Body Good.
destruct(Move site x args b ls rt At Here Enter v y Body Good)as(H & Re).
exact(conj H(proj1(Re(proj2(Yc09 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))))).
- exact(Yj2Y pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgE x child floor).
{ apply(YtZ p x child floor Fr Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcG x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(Yc09 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)as TablesX.
exact(Yj25 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
Qed.
End Prologue.
End Qc2V.

Module Qc2W.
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
Import QIQ QMx QbPf Qpa Qas QT Qah QeO Qel QfF Qce QZ QbF Qap QaE QbK QaV QQ QdW QJ Qac QN QdY Qaer QmS QwQ QhH Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(Ybh8 pre bs pl rows n bo arr tx log builder msg fence first).

Lemma Yc1a(x y:S):Yl y=Yl x -> Ready x ->Ready y.
Proof.
intros E(H & R);split.
- exact(YNk pre bs pl rows n bo arr tx log builder msg fence first x y E H).
- exact(proj1(Yx8 x y bs tx msg E R)).
Qed.

Lemma YgAy(x y:S)ev rec:
Ready x ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YahX ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,Yen ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1(proj1 R)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
refine(YdKT pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R Ptr _ Al _ _ _ Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Bound;apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YgAz(s t:S)ev rec ret:
mapped s ->Ybd s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Ready z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Yc1a z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(Yc1a u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(YgAy st u ev rec(Yc1a z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(Yc1a last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(YIT _ _ _ _ R Tail)as(G & W).
refine(YgAy before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qc2W.
